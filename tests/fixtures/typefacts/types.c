/* Types the CPG does not carry, answered by scripts/type_probe.py (the C compiler). */
#include <string.h>
#include <fcntl.h>
#define LIMIT 7
#define HIGH ((unsigned char)200 + 100)

int same(int i) { return strcmp("ab", i ? "ab" : "cd") == 0; }
int longer(int n) { return strlen("abc") > (size_t)n; }
int macro_name(int x) { return x == LIMIT; }
int macro_body(int x) { return x < HIGH; }
/* Text from inside a macro is recorded expanded, and answered from the preprocessed file. */
#define SAME_AS_FIRST(s, i) ((s)[i] == (s)[0])
int in_macro(int i) { char s[2]; s[0] = 'a'; s[1] = 'b'; return SAME_AS_FIRST(s, i); }
int from_missing_header(int x) { return x == O_CREAT; }

/* CASES
same(1) REFUSE-OK
same(0) REFUSE-OK
longer(2) REFUSE-OK
macro_name(7)
macro_name(8)
macro_body(299)
macro_body(300)
in_macro(0)
in_macro(1)
from_missing_header(0)
from_missing_header(64)
*/
