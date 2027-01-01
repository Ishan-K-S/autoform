/* File-scope variables start with the values the compiled program gives them. One whose
 * value is unknown, or that can change unseen, is refused where it is read. */
#define BASE 5
static int base = BASE;
static int zero;
int negative = -3, expression = 1 << 4;
static unsigned char wrapped = 300;
static const int table[4] = {4, 5, 6};
static int filled[3] = {[2] = 9};
static int scratch[4];
static struct { int a; int b[2]; } anon;
struct P { int x; int y; };
static struct P pt = {.y = 8, .x = 7};
static const struct P pts[2] = {{1, 2}, {3}};
static int counter;
static int twice(int v) { return 2 * v; }
static int (*hook)(int) = twice;
static int *missing = 0;
static int target;

int read_init(int k) { return base + k; }
int read_zero(int k) { return zero + k; }
int read_folded(int k) { return negative + expression + k; }
int read_wrapped(int k) { return wrapped + k; }
int read_table(int k) { return table[k]; }
int read_filled(int k) { return filled[k]; }
int write_array(int k) { scratch[1] = k; scratch[1] += 1; return scratch[1] + scratch[0]; }
int struct_field(int k) { return pt.x * 10 + pt.y + k; }
int write_struct(int k) { anon.a = k; anon.b[1] = k + 1; return anon.a + anon.b[1] + anon.b[0]; }
int array_of_struct(int k) { return pts[k].x * 10 + pts[k].y; }
static void bump(void) { counter = counter + 1; }
int across_calls(int k) { bump(); bump(); return counter + k; }
int call_hook(int k) { return hook(k); }
int null_check(int k) { return missing == 0 && k; }
int through_pointer(int k) { int *p = &target; *p = k; return target; }
int shadow(int k) { int base = 100; return base + k; }

/* CASES
read_init(1)
read_zero(1)
read_folded(1)
read_wrapped(1)
read_table(1)
read_table(3)
read_filled(2)
read_filled(0)
write_array(4)
struct_field(1)
write_struct(2)
array_of_struct(0)
array_of_struct(1)
across_calls(1)
call_hook(4) REFUSE-OK
null_check(1) REFUSE-OK
through_pointer(3) REFUSE-OK
shadow(1)
*/
