/* C has one null pointer: `0`, `NULL` and `(T *)0` all compare equal (C 6.3.2.3p3). */
#include <stddef.h>
#define AT(a,i) ((a)[i])
int zero_vs_null(int x) { int *p = 0; return p == NULL; }
int null_vs_zero(int x) { int *p = NULL; return p == 0; }
int null_vs_null(int x) { int *p = NULL; return p == NULL; }
int zero_ne_null(int x) { int *p = 0; return p != NULL; }
int null_ne_zero(int x) { int *p = NULL; return p != 0; }
int zero_vs_nullvar(int x) { int *p = 0; int *q = NULL; return p == q; }
int cast_vs_zero(int x) { int *p = (int *)0; return p == 0; }
int local_vs_null(int x) { int v = x; int *p = &v; return p != NULL; }
int local_vs_zero(int x) { int v = x; int *p = &v; return p == 0; }
int macro_null(int x) { int *s[2]; s[0] = 0; return AT(s,0) == NULL; }
int char_zero_vs_null(int x) { char *p = 0; return p == NULL; }
int int_zero_stays(int x) { return x == 0; }

/* CASES
zero_vs_null(1)
null_vs_zero(1)
null_vs_null(1)
zero_ne_null(1)
null_ne_zero(1)
zero_vs_nullvar(1)
cast_vs_zero(1) REFUSE-OK
local_vs_null(5)
local_vs_zero(5)
macro_null(1)
char_zero_vs_null(1) REFUSE-OK
int_zero_stays(0)
int_zero_stays(3)
*/
