/* C enum constants are their values, and enum variables are not structs.
 * A refusal is acceptable; a value that differs from the compiled program's is not. */
typedef enum { OFF, ON } Switch;
enum color { RED, GREEN, BLUE = -3, AFTER, MASK = 1 << 4, BOTH = MASK | 2, LAST };
struct Box { enum color c; };

int implicit(int k) { return GREEN + k; }
int explicit_value(int k) { return BLUE + k; }
int after_explicit(int k) { return AFTER + k; }
int shifted(int k) { return MASK + k; }
int combined(int k) { return BOTH + LAST + k; }
int typedef_constant(int k) { return ON + k; }
int enum_local(int k) { enum color c = k ? BLUE : RED; return c == BLUE; }
int enum_local_value(int k) { enum color c = k ? MASK : GREEN; return c; }
int enum_differs(int k) { enum color c = k ? GREEN : RED; return c != GREEN; }
int enum_field(int k) { struct Box b; b.c = k ? GREEN : BLUE; return b.c == GREEN; }
int enum_vs_int(int k) { enum color c = BLUE; return c == k; }
int typedef_local(int k) { Switch s = k ? ON : OFF; return s == ON; }
int in_switch(int k) { switch (k) { case GREEN: return 10; case MASK: return 20; default: return 30; } }
int shadowed(int k) { int GREEN = k + 100; return GREEN; }

/* CASES
implicit(1)
explicit_value(1)
after_explicit(0)
shifted(1)
combined(0)
typedef_constant(1)
enum_local(1)
enum_local(0)
enum_local_value(1)
enum_local_value(0)
enum_differs(1)
enum_differs(0)
enum_field(1)
enum_field(0)
enum_vs_int(-3)
enum_vs_int(3)
typedef_local(1) REFUSE-OK
typedef_local(0) REFUSE-OK
in_switch(1)
in_switch(16)
in_switch(2)
shadowed(5)
*/
