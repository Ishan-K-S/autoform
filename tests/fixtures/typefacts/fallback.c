/* Operands Joern may leave untyped, where the general type lookup falls back to clang:
 * casts, `*p`, `&x`, `sizeof`, `++` and pointer comparisons, mostly behind macros.
 * A refusal is acceptable; a value different from the compiled program's is not. */
#include <string.h>
typedef unsigned char byte;
typedef struct Box Box;
struct Box { int n; byte b; char *s; int *p; };
#define PICK(c, a, b) ((c) ? (a) : (b))
#define FIRST(p) (*(p))
#define SLOT(x) ((x).n)
#define AS_BYTE(e) ((byte)(e))

int cast_pick(int c) { return AS_BYTE(PICK(c, 300, 5)); }
int deref_pick(int c) { int x = 11, y = 22; return FIRST(PICK(c, &x, &y)); }
int size_pick(int c) { byte x = 1; int y = 2; return (int)sizeof(PICK(c, x, y)); }
int size_field(void) { Box b; return (int)sizeof(b.b); }
int size_deref(void) { Box *b = 0; return (int)sizeof(FIRST(b).s); }
int inc_slot(int k) { Box a; a.n = k; SLOT(a)++; return SLOT(a); }
int inc_byte(int k) { Box a; a.b = k; a.b++; return a.b; }
int through_box(int k) { int x = k; Box a; a.p = &x; FIRST(a.p) += 1; return x; }
int null_field(int c) { int x = 0; Box a; a.p = PICK(c, &x, 0); return a.p == 0; }
int same_name(int c) { Box a; a.s = PICK(c, "ab", "cd"); return strcmp(a.s, "ab") == 0; }
int first_char(int c) { Box a; a.s = PICK(c, "ab", "cd"); return FIRST(a.s) == 'a'; }
int same_pointer(int c) { int x = 0, y = 0; Box a; a.p = PICK(c, &x, &y); return a.p == &x; }

/* CASES
cast_pick(1) REFUSE-OK
cast_pick(0) REFUSE-OK
deref_pick(1) REFUSE-OK
deref_pick(0) REFUSE-OK
size_pick(1) REFUSE-OK
size_field() REFUSE-OK
size_deref() REFUSE-OK
inc_slot(4) REFUSE-OK
inc_byte(255) REFUSE-OK
through_box(9) REFUSE-OK
null_field(1) REFUSE-OK
null_field(0) REFUSE-OK
same_name(1) REFUSE-OK
same_name(0) REFUSE-OK
first_char(1) REFUSE-OK
first_char(0) REFUSE-OK
same_pointer(1) REFUSE-OK
same_pointer(0) REFUSE-OK
*/
