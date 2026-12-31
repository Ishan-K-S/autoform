/* `==` / `!=` between plain `char` and a constant in 0..127 does not depend on whether
   `char` is signed (C 6.2.5p15); a character constant has type `int` (C 6.4.4.4p10). */
int eq_star(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return s[i] == '*'; }
int ne_star(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return s[i] != '*'; }
int eq_zero(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return s[i] == 0; }
int eq_newline(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return '\n' == s[i]; }
int eq_top(int i) { char s[2]; s[0] = '\x7f'; s[1] = 'a'; return s[i] == 127; }
int int_vs_literal(int x) { return x == 'z'; }
int int_below(int x) { return x < 'a'; }
/* A value too wide for a `char` must be truncated by the time it is compared. */
int assign_wide(int x) { char ch; ch = x; return ch == '*'; }
int init_wide(int x) { char ch = x; return ch != '*'; }
static int param_sink(char ch) { return ch == '*'; }
int through_param(int x) { return param_sink(x); }
static char ret_char(int x) { return x; }
int through_return(int x) { return ret_char(x) == '*'; }
int array_store(int x) { char z[2]; z[0] = x; return z[0] == '*'; }
int two_chars(int x) { char z[2]; char w = x; z[0] = '*'; return w == z[0]; }
int char_less(int i) { char s[1]; s[0] = 'z'; return s[i] < 'a'; }
int char_eq_high(int i) { char s[1]; s[0] = 'z'; return s[i] == 200; }

/* CASES
eq_star(1)
eq_star(0)
ne_star(1)
ne_star(0)
eq_zero(3)
eq_zero(0)
eq_newline(2)
eq_newline(1)
eq_top(0)
eq_top(1)
int_vs_literal(122)
int_vs_literal(-134)
int_below(96)
int_below(97)
assign_wide(298)
assign_wide(-214)
assign_wide(43)
init_wide(298)
through_param(298)
through_return(298)
array_store(298)
two_chars(298)
two_chars(43)
char_less(0) MUST-HOLE
char_eq_high(0) MUST-HOLE
*/
