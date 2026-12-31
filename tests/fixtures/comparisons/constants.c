/* Constants from headers outside the analysed sources are their values. One with no
 * integer value is refused; reading it as an unknown name gave wrong answers. */
#include <stdbool.h>
#include <stdio.h>
#include <limits.h>
#include <errno.h>
int ret_const(int k) { (void)k; return SEEK_END; }
int eq_nonzero(int k) { return k == SEEK_END; }
int eq_zero(int k) { return k == SEEK_SET; }
int neq_nonzero(int k) { return k != SEEK_END; }
int branch(int k) { if (k == SEEK_END) return 10; return 20; }
int stored(int k) { int rc = SEEK_CUR; if (k) return rc; return 7; }
int plus(int k) { return SEEK_END + k; }
int negative(int k) { return EOF + k; }
int less(int k) { return k < INT_MAX; }
int error_code(int k) { return k == ENOENT; }
int logical(int k) { bool ok = true; if (k) ok = false; if (ok) return 1; return 2; }
int as_switch(int k) { switch (k) { case SEEK_END: return 1; default: return 2; } }
int not_a_constant(int k) { errno = 0; return errno + k; }
int pointer_constant(int k) { return stderr != 0 && k; }

/* CASES
ret_const(0)
eq_nonzero(2)
eq_zero(0)
neq_nonzero(2)
branch(2)
stored(1)
plus(1)
negative(5)
less(5)
error_code(2)
logical(0)
logical(1)
as_switch(2)
as_switch(3)
not_a_constant(3) REFUSE-OK
pointer_constant(1) REFUSE-OK
*/
