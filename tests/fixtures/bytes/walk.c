/* Spec 011 T083: byte-pointer arithmetic, differences, ordering and equality over local
   byte arrays, through the element-typed pointer operations (research.md §31). */
int sum_walk(int n) {
  unsigned char buf[8];
  unsigned char *p, *end;
  int i, s = 0;
  for (i = 0; i < 8; i++) buf[i] = (unsigned char)(i * 3 + n);
  p = buf;
  end = buf + 8;
  while (p < end) { s += *p; p++; }
  return s;
}

int span(int a, int b) {
  char z[16];
  char *p = z + a;
  char *q = z + b;
  return (int)(q - p);
}

int advance(int n) {
  char z[16];
  char *p = z;
  p += n;
  p -= 2;
  return (int)(p - z);
}

int find_byte(int c) {
  unsigned char z[6];
  unsigned char *p = z, *zEnd = z + 6;
  int i;
  for (i = 0; i < 6; i++) z[i] = (unsigned char)(97 + i);
  while (p != zEnd && *p != c) p++;
  return p == zEnd ? -1 : (int)(p - z);
}

int back_walk(int n) {
  char z[10];
  char *p = z + 9;
  int steps = 0;
  while (p > z + n) { p--; steps++; }
  return steps;
}

/* A pointer kept in a struct field and stepped there. */
struct cur { unsigned char *at; unsigned char *end; };
int field_walk(int n) {
  unsigned char buf[5];
  struct cur c;
  int s = 0, i;
  for (i = 0; i < 5; i++) buf[i] = (unsigned char)(i + n);
  c.at = buf; c.end = buf + 5;
  while (c.at < c.end) { s += *c.at; c.at++; }
  return s;
}

/* CASES
sum_walk(1)
sum_walk(5)
span(2, 9)
span(9, 2)
advance(7)
find_byte(100)
find_byte(120)
back_walk(3)
back_walk(9)
field_walk(2)
*/
