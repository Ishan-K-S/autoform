/* `==` / `!=` between plain `char` and a constant in 0..127 does not depend on whether
   `char` is signed (C 6.2.5p15); a character constant has type `int` (C 6.4.4.4p10). */
int eq_star(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return s[i] == '*'; }
int ne_star(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return s[i] != '*'; }
int eq_zero(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return s[i] == 0; }
int eq_newline(int i) { char s[4]; s[0] = 'a'; s[1] = '*'; s[2] = '\n'; s[3] = 0; return '\n' == s[i]; }
int eq_top(int i) { char s[2]; s[0] = '\x7f'; s[1] = 'a'; return s[i] == 127; }
int int_vs_literal(int x) { return x == 'z'; }
int int_below(int x) { return x < 'a'; }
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
char_less(0) MUST-HOLE
char_eq_high(0) MUST-HOLE
*/
