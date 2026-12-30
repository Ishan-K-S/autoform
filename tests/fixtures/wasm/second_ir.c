/* Second IR (Autoform/Lang/Wasm): constructs the clang -> wasm64 route must carry through
   relocation and the Lean semantics -- function pointers through the indirect table,
   static data, struct copies (memcpy), recursion, switch tables, 64-bit and unsigned
   arithmetic. Run: scripts/c_fixture_check.py --wasm-only tests/fixtures/wasm/second_ir.c */
struct pair { long a; int b; char tag[12]; };

static int twice(int x) { return 2 * x; }
static int thrice(int x) { return 3 * x; }
static int (*const ops[2])(int) = { twice, thrice };
static const char greeting[] = "hello, wasm";
static int counter = 40;

int via_table(int i, int x) { return ops[i & 1](x); }
int via_local_pointer(int x) { int (*f)(int) = x > 0 ? twice : thrice; return f(x); }
int static_string(int i) { return greeting[i % 11]; }
int bump_global(int n) { counter += n; return counter; }
long copy_struct(int n) {
  struct pair p = { 7, n, "abcdefghijk" }, q;
  q = p;
  return q.a * 100 + q.b + q.tag[10];
}
int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int dispatch(int c) {
  switch (c) { case 0: return 11; case 1: return 22; case 2: return 33; case 3: return 44;
               case 4: return 55; default: return -1; }
}
long long mix64(long long x) { return (x * 6364136223846793005LL + 1442695040888963407LL) >> 17; }
unsigned umix(unsigned x) { return (x >> 3) ^ (x << 29) ^ 0xdeadbeefu; }
int strlen_local(int n) { char b[16]; int i; for (i = 0; i < n && i < 15; i++) b[i] = 'x'; b[i] = 0;
                          int k = 0; while (b[k]) k++; return k; }
int float_math(int x) { double d = x; return (int)(d * 1.5); }

/* CASES
via_table(0, 21)
via_table(1, 21)
via_local_pointer(5)
via_local_pointer(-5)
static_string(1)
static_string(15)
bump_global(2)
copy_struct(9)
fib(15)
dispatch(3)
dispatch(9)
mix64(123456789)
umix(305419896)
strlen_local(9)
float_math(4) REFUSE-OK
*/
