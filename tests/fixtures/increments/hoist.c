/* `++`/`--` used as a value inside a statement. A refusal is acceptable; a value that
 * differs from the compiled program's is not. */
typedef unsigned char u8;

int write_walk(int k) { u8 b[4]; u8 *p = b; *p++ = k; *p++ = k + 1; return b[0] * 1000 + b[1] + (int)(p - b); }
int read_walk(int k) { u8 b[3]; u8 *p = b; int c; b[0] = k; b[1] = k + 1; b[2] = 0; c = *p++; return c * 1000 + *p; }
int copy_walk(int k) { u8 a[2], b[2]; u8 *s = a, *d = b; a[0] = k; a[1] = 9; *d++ = *s++; *d = *s; return b[0] * 100 + b[1]; }
int int_walk(int k) { int b[3]; int *p = b; *p++ = k; *p++ = 2 * k; return b[0] * 100 + b[1] + (int)(p - b); }
int pre_walk(int k) { u8 b[3]; u8 *p = b; b[0] = 1; b[1] = k; b[2] = 3; return *++p; }
int index_post(int k) { int a[3]; int i = 0; a[i++] = k; a[i++] = k + 1; return a[0] * 100 + a[1] * 10 + i; }
int index_pre(int k) { int a[3]; int i = 0; a[0] = 0; a[++i] = k; return a[1] * 10 + i; }
int index_down(int k) { int a[2]; int n = 2; a[--n] = k; a[--n] = k + 1; return a[0] * 100 + a[1] + n; }
int element_address(int k) { int a[2]; int n = 0; int *p; a[0] = 0; a[1] = 0; p = &a[n++]; *p = k; return a[0] * 10 + n; }
int in_if(int k) { u8 b[2]; u8 *p = b; b[0] = k; b[1] = 7; if (*p++ == 5) return *p; return 100 + *p; }
int returned(int k) { int a[2]; int i = 0; a[0] = k; a[1] = k + 1; return a[i++]; }
static int twice(int x) { return 2 * x; }
int as_argument(int k) { int i = k; int r = twice(i++); return r * 100 + i; }
/* Not to be moved: not always evaluated, or the name appears twice. */
int short_circuit(int k) { int i = 0; int a[2]; a[0] = k; a[1] = 0; if (k && a[i++]) return 10 + i; return i; }
int ternary(int k) { int i = 0; int a[2]; a[0] = 4; a[1] = 5; int r = k ? a[i++] : 0; return r * 10 + i; }
int used_twice(int k) { int a[3]; int i = 0; a[0] = k; a[1] = 0; a[2] = 0; a[i++] = i + 1; return a[0] * 10 + i; }
int in_loop(int k) { u8 b[4]; u8 *p = b; int n = 0; b[0] = k; b[1] = 2; b[2] = 3; b[3] = 0; while (*p++) n++; return n * 10 + (int)(p - b); }

/* CASES
write_walk(5) REFUSE-OK
write_walk(255) REFUSE-OK
read_walk(5) REFUSE-OK
copy_walk(4) REFUSE-OK
int_walk(6) REFUSE-OK
pre_walk(8) REFUSE-OK
index_post(3) REFUSE-OK
index_pre(3) REFUSE-OK
index_down(3) REFUSE-OK
element_address(6) REFUSE-OK
in_if(5) REFUSE-OK
in_if(6) REFUSE-OK
returned(9) REFUSE-OK
as_argument(4) REFUSE-OK
short_circuit(0) REFUSE-OK
short_circuit(1) REFUSE-OK
ternary(0) REFUSE-OK
ternary(1) REFUSE-OK
used_twice(1) REFUSE-OK
in_loop(1) REFUSE-OK
in_loop(0) REFUSE-OK
*/
