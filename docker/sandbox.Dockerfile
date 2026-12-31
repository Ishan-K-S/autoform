# Test sandbox: every heavy check (lake build, fixture cross-checks, pytest, Joern) runs
# here under hard resource caps set by scripts/sandbox.sh, so a runaway build is killed
# inside the container instead of exhausting the host.
FROM ubuntu:24.04

ARG LEAN_TOOLCHAIN
ARG PY_REQS
ENV DEBIAN_FRONTEND=noninteractive \
    ELAN_HOME=/opt/elan \
    PATH=/opt/elan/bin:/opt/venv/bin:$PATH \
    JAVA_HOME=/usr/lib/jvm/java-21-openjdk-arm64 \
    PYTHONDONTWRITEBYTECODE=1 \
    LANG=C.UTF-8 LC_ALL=C.UTF-8

# clang 18 from Ubuntu has the wasm32/wasm64 targets the second IR needs; cc is the
# native oracle; the JDK runs a mounted Joern for the core-path checks.
# Pipelining off and retries on: package downloads through some proxies arrive
# corrupted ("Hash Sum mismatch") otherwise.
RUN printf 'Acquire::http::Pipeline-Depth "0";\nAcquire::Retries "5";\nAcquire::http::No-Cache "true";\n' \
      > /etc/apt/apt.conf.d/99autoform \
    && apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git build-essential clang lld python3 python3-venv \
      openjdk-21-jdk-headless zstd unzip \
    && rm -rf /var/lib/apt/lists/*

RUN curl -sSfL https://elan.lean-lang.org/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --no-modify-path --default-toolchain "${LEAN_TOOLCHAIN}" \
    && elan toolchain install "${LEAN_TOOLCHAIN}" && elan default "${LEAN_TOOLCHAIN}" \
    && rm /tmp/elan-init.sh && chmod -R a+rX /opt/elan

# Several scripts look for Lean at ~/.elan/bin, where elan-init puts it by default.
RUN ln -s /opt/elan /root/.elan

RUN python3 -m venv /opt/venv && /opt/venv/bin/pip install --quiet pytest ${PY_REQS}

# A named volume is mounted here so the Linux build never touches the host's .lake.
RUN mkdir -p /work/.lake && chmod 777 /work/.lake
WORKDIR /work
