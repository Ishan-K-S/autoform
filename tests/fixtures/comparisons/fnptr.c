/* `==`/`!=` on function pointers, which Joern often types as plain `void`. The enum cases
 * stay refused: enum constants have no values in the translation yet.
 * A refusal is acceptable; a value that differs from the compiled program's is not. */
typedef enum { OFF, ON } Switch;
enum color { RED, GREEN, BLUE = -3 };
typedef void (*Callback)(void *);
static void first(void *p) { (void)p; }
static void second(void *p) { (void)p; }
struct Box { enum color c; Callback f; };

int enum_param(int k) { enum color c = k ? BLUE : RED; return c == BLUE; }
int enum_differs(int k) { enum color c = k ? GREEN : RED; return c != GREEN; }
int enum_field(int k) { struct Box b; b.c = k ? GREEN : BLUE; return b.c == GREEN; }
int enum_negative(int k) { enum color c = BLUE; return c == k; }
int typedef_enum(int k) { Switch s = k ? ON : OFF; return s == ON; }
int same_function(int k) { Callback f = k ? first : second; return f == first; }
int function_null(int k) { Callback f = k ? first : 0; return f == 0; }
int function_field(int k) { struct Box b; b.f = k ? second : first; return b.f != second; }
int two_pointers(int k) { Callback f = k ? first : second; Callback g = first; return f == g; }

/* CASES
enum_param(1) REFUSE-OK
enum_param(0) REFUSE-OK
enum_differs(1) REFUSE-OK
enum_differs(0) REFUSE-OK
enum_field(1) REFUSE-OK
enum_field(0) REFUSE-OK
enum_negative(-3) REFUSE-OK
enum_negative(3) REFUSE-OK
typedef_enum(1) REFUSE-OK
typedef_enum(0) REFUSE-OK
same_function(1) REFUSE-OK
same_function(0) REFUSE-OK
function_null(1) REFUSE-OK
function_null(0) REFUSE-OK
function_field(1) REFUSE-OK
function_field(0) REFUSE-OK
two_pointers(1) REFUSE-OK
two_pointers(0) REFUSE-OK
*/
