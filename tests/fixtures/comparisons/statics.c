/* A `static` inside a function keeps its value between calls. One with no usable starting
 * value, or that can change unseen, is refused where it is read. */
static int next(void) { static int n = 0; n = n + 1; return n; }
int twice_called(int k) { next(); return next() + k; }
static int from_five(void) { static int n = 5; n += 2; return n; }
int keeps_start(int k) { from_five(); return from_five() + k; }
static int no_init(void) { static int z; z++; return z; }
int zero_start(int k) { no_init(); return no_init() + k; }
static int first_call(void) { static int done = 0; if (done) return 2; done = 1; return 1; }
int once(int k) { int a = first_call(); return a * 10 + first_call() + k; }
static int separate_a(void) { static int c = 10; return ++c; }
static int separate_b(void) { static int c = 20; return ++c; }
int own_slots(int k) { separate_a(); return separate_a() * 100 + separate_b() + k; }
static int slot(int i, int v) { static int a[3] = {1, 2, 3}; a[i] += v; return a[i]; }
int array_kept(int k) { slot(1, k); return slot(1, k); }
static int record(int v) { static struct { int sum; int n; } s; s.sum += v; s.n++; return s.sum * 10 + s.n; }
int struct_kept(int k) { record(k); return record(k); }
int const_table(int k) { static const int t[4] = {4, 5, 6, 7}; return t[k]; }
static void set(int *p) { *p = 9; }
int address_taken(int k) { static int n = 1; set(&n); return n + k; }
int assigned_later(int k) { static int n = 3; int old = n; n = k; return old; }
int shadowed(int k) { static int n = 1; { static int n = 2; n++; } return n + k; }

/* CASES
twice_called(0)
keeps_start(0)
zero_start(0)
once(0)
own_slots(0)
array_kept(5)
struct_kept(4)
const_table(2)
address_taken(1) REFUSE-OK
assigned_later(8)
shadowed(0) REFUSE-OK
*/
