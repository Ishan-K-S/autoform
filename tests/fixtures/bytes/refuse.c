/* Spec 011 T083: MUST-REFUSE byte-pointer shapes. Each must end in a hole in Lean, never a
   value: the native results show what a wrong translation could have claimed. */
struct pair { int a; int b; };

int laundering(int k) {
  int x[4];
  void *v;
  char *c;
  x[0] = 0x01020304; x[1] = 5; x[2] = 6; x[3] = 7;
  v = x;
  c = v;
  c = c + k;          /* one BYTE into an int array: not element k */
  return (int)(c - (char *)v);
}

int struct_bytes(int n) {
  struct pair s;
  unsigned char *b;
  s.a = 1; s.b = 2;
  b = (unsigned char *)&s;
  b = b + n;           /* (u8*)pObj + n */
  return (int)(b - (unsigned char *)&s);
}

int cross_objects(int n) {
  char a[4], b[4];
  char *p = a, *q = b + n;
  return (int)(q - p);  /* difference across two arrays: undefined in C */
}

int past_end(int n) {
  char a[4];
  char *p = a;
  p = p + 4 + n;       /* more than one past the end */
  return (int)(p - a);
}

/* CASES
laundering(1) MUST-HOLE
struct_bytes(4) MUST-HOLE
cross_objects(1) MUST-HOLE
past_end(1) MUST-HOLE
*/
