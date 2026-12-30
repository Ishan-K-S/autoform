/* Spec 011 T064: unary `+` is the integer promotion of its operand (C 6.5.3.3). */
int plus_literal(void) { return +1; }
int plus_var(int x) { return +x; }
int plus_char(int c) { signed char ch = (signed char)c; return +ch * 2; }
long long plus_wide(long long x) { return +x + +4503599627370496LL; }
int plus_neg(int x) { return -+x; }
unsigned plus_unsigned(int x) { unsigned char u = (unsigned char)x; return +u + 1u; }

/* CASES
plus_literal()
plus_var(-7)
plus_var(41)
plus_char(-3)
plus_char(100)
plus_wide(5)
plus_neg(9)
plus_unsigned(300)
*/
