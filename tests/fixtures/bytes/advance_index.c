/* `p[k]` after `p` has moved reads relative to where `p` is now, not where it started. */
static int sum_param(const unsigned char *z, int n) {
  unsigned s = 0;
  z += n;
  s += (unsigned)z[0];
  s = s * 100 + z[1];
  return (int)s;
}
int param_index(int n) { return sum_param((const unsigned char *)"abcdefgh", n); }

static int sum_local(const char *zIn, int n) {
  const unsigned char *z = (const unsigned char *)zIn;
  unsigned a = 0, b = 0;
  while (n >= 4) {
    a += z[0];
    b += z[3];
    z += 4;
    n -= 4;
  }
  return (int)(a * 1000 + b);
}
int local_index(int n) { return sum_local("abcdefghijkl", n); }

static int both(const unsigned char *z) {
  z++;
  return z[0] * 1000 + *z + z[1];
}
int mixed(int k) { return both((const unsigned char *)"abc") + k; }

/* CASES
param_index(0)
param_index(2)
param_index(5)
local_index(4)
local_index(12)
mixed(0)
*/
