/* Spec 011 T065: an augmented assignment duplicates its target, so the index must be
   re-evaluable. Arithmetic on pure operands is; division only by a non-zero literal. */
int set_bit(int i) {
  unsigned a[4] = {0, 0, 0, 0};
  a[i / 32] |= 1u << (i % 32);
  return (int)(a[0] ^ (a[1] * 3u) ^ (a[2] * 5u) ^ (a[3] * 7u));
}

int bump_pair(int k) {
  int v[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  v[k * 2 + 1] += 10;
  v[(k + 1) & 7] -= 3;
  v[7 - k] ^= 0xff;
  return v[0] + v[1] * 2 + v[2] * 3 + v[3] * 4 + v[4] * 5 + v[5] * 6 + v[6] * 7 + v[7] * 8;
}

int incr_shift(int n) {
  int c[4] = {0, 0, 0, 0};
  int j;
  for (j = 0; j < n; j++) c[j >> 2]++;
  return c[0] * 1000 + c[1] * 100 + c[2] * 10 + c[3];
}

int incr_plain(int n) {
  int c[4] = {0, 0, 0, 0};
  int j;
  for (j = 0; j < n; j++) c[j & 3]++;
  c[1]--;
  ++c[2];
  return c[0] * 1000 + c[1] * 100 + c[2] * 10 + c[3];
}

struct acc { int hits[4]; };
int incr_field(int n) {
  struct acc a;
  struct acc *p = &a;
  int j;
  for (j = 0; j < 4; j++) a.hits[j] = 0;
  for (j = 0; j < n; j++) p->hits[(j + 1) % 4]++;
  return a.hits[0] * 1000 + a.hits[1] * 100 + a.hits[2] * 10 + a.hits[3];
}

int div_by_var(int d) {
  int v[4] = {1, 2, 3, 4};
  v[8 / d] += 1;
  return v[0] + v[1] + v[2] + v[3];
}

int impure_index_boxed(int k) {
  int v[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  v[k++] += 10;
  v[k++]++;
  return v[0] + v[1] * 10 + v[2] * 100 + v[3] * 1000 + k * 100000;
}

int impure_index_plain(int k) {
  int v[8];
  int i;
  for (i = 0; i < 8; i++) v[i] = i + 1;
  v[k++] += 10;
  return v[0] + v[1] * 10 + v[2] * 100 + v[3] * 1000 + k * 100000;
}

/* CASES
set_bit(0)
set_bit(37)
set_bit(127)
bump_pair(0)
bump_pair(3)
incr_shift(9)
incr_shift(16)
incr_plain(9)
incr_field(7)
div_by_var(4) REFUSE-OK
impure_index_boxed(1) REFUSE-OK
impure_index_plain(1) REFUSE-OK
*/
