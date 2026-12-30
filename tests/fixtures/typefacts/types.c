/* Types the CPG does not carry, answered by scripts/type_probe.py (the C compiler). */
#include <string.h>
#include <fcntl.h>
#define LIMIT 7
#define HIGH ((unsigned char)200 + 100)

int same(int i) { return strcmp("ab", i ? "ab" : "cd") == 0; }
int longer(int n) { return strlen("abc") > (size_t)n; }
int macro_name(int x) { return x == LIMIT; }
int macro_body(int x) { return x < HIGH; }
int from_missing_header(int x) { return x == O_CREAT; }

/* CASES
same(1) REFUSE-OK
same(0) REFUSE-OK
longer(2) REFUSE-OK
macro_name(7)
macro_name(8)
macro_body(299)
macro_body(300)
from_missing_header(0) MUST-HOLE
*/
