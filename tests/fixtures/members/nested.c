/* Field types of structs and unions declared together with their first use.
 * Core has no `malloc` model yet, so these end in a hole; a wrong value still fails. */
#include <stdlib.h>
/* CASES
nested_tag(0, 3) REFUSE-OK
nested_tag(5, -2) REFUSE-OK
nested_tag(-1, 7) REFUSE-OK
anonymous_union(0, 0) REFUSE-OK
anonymous_union(1, 100) REFUSE-OK
anonymous_union(2, -1) REFUSE-OK
declared_with_variable(0, 0) REFUSE-OK
declared_with_variable(300, 5) REFUSE-OK
declared_with_variable(-1, -1) REFUSE-OK
*/
struct Outer {
  unsigned int total;
  struct _bucket { unsigned int count; int weight; } *bucket;
  union { unsigned char bytes[(8*2)]; unsigned int words[(16/4)]; } u;
};
struct State { unsigned char n; unsigned int s; };

int nested_tag(int c, int w) {
  struct _bucket *p = malloc(sizeof(struct _bucket));
  p->count = (unsigned int)c;
  p->weight = w;
  return (p->count > 0) + (p->count - 1 > 100) + p->weight;
}

int anonymous_union(int i, int v) {
  struct Outer *p = malloc(sizeof(struct Outer));
  p->u.words[1] = (unsigned int)v;
  return (p->u.words[1] - 1 > 10) + (p->u.words[1] & 7);
}

int declared_with_variable(int n, int k) {
  struct State *p = malloc(sizeof(struct State));
  p->n = (unsigned char)n;
  p->s = (unsigned int)k;
  return (p->n - k > 0) + (p->s + p->s > 5u) + p->n;
}
