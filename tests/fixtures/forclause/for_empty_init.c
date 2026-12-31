/* Spec 011 T062: Joern's `<empty>` placeholder (elided for-init, null-statement body)
   must translate as nothing, and the loops around it must still run. */
int sum_from(int i, int n) {
  int s = 0;
  for (; i < n; i++) s += i;
  return s;
}

int first_set_bit(int m) {
  int k;
  if (m == 0) return -1;
  for (k = 0; !(m & (1 << k)); k++);
  return k;
}

int count_until_zero(int n) {
  int c = 0;
  for (;;) {
    if (n <= 0) break;
    n -= 3;
    c++;
  }
  return c;
}

int skip_high_bits(int v) {
  int steps = 0;
  while ((v >>= 1) > 3);
  for (; v > 0; v--) steps++;
  return steps;
}

int cond_only(int n) { int s = 0; for (; n > 0;) { n--; s += 2; } return s; }
int step_only(int n) { int s = 0; for (;; n--) { if (n <= 0) break; s++; } return s; }
int init_step(int n) { int s = 0, i; for (i = 0;; i++) { if (i >= n) break; s += i; } return s; }
int init_cond(int n) { int s = 0, i; for (i = 0; i < n;) { s += i; i++; } return s; }
int continue_in_for(int n) { int s = 0, i; for (i = 0;; i++) { if (i >= n) break; if (i & 1) continue; s += i; } return s; }

/* CASES
sum_from(2, 7)
sum_from(9, 3)
first_set_bit(40)
first_set_bit(1)
first_set_bit(0)
count_until_zero(10)
count_until_zero(0)
skip_high_bits(1000)
skip_high_bits(2)
cond_only(5)
step_only(4)
init_step(6)
init_cond(5)
continue_in_for(9)
continue_in_for(0)
*/
