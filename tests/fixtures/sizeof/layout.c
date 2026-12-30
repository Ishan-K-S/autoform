/* Spec 011 T068-T070: sizeof of aggregates, unsized initialized arrays, file-local
   typedefs, and the offsetof idiom, each answered by the C compiler at the site. */
typedef unsigned char u8;
typedef struct Item { const char *zName; int nRef; double rScore; u8 flags; } Item;
struct Cmd { const char *zCmd; int (*xFunc)(int); int nArg; };
static const char *azRowid[] = { "rowid", "oid", "_rowid_", "rowid_alias" };
static const int aHard[] = { 1, 2, 3, 5, 8, 13, 21 };
typedef struct Hdr { u8 iVersion; unsigned int aSalt[2]; long long iChange; Item aItem[3]; } Hdr;
#define AF_OFFSETOF(S, F) ((unsigned long)((char *)&((S *)0)->F))
#define AF_OFFSETOF2(ST, M) ((unsigned long)((char*)&((ST*)0)->M - (char*)0))
/* SQLite's own fallback spelling: `size_t` is unknown to the frontend (no <stddef.h>
   here), so `(size_t)(...)` reaches the exporter as a call through a pointer named
   `size_t`. The native build defines it. */
#if AF_NATIVE
typedef unsigned long size_t;
#endif
#define AF_SQLITE_OFFSETOF(ST,M) ((size_t)((char*)&((ST*)0)->M - (char*)0))
#define AF_INTOFF(ST, M) ((unsigned long)((int*)&((ST*)0)->M - (int*)0))

int size_item(void) { return (int)sizeof(Item); }
int size_cmd(void) { return (int)sizeof(struct Cmd); }
int size_deref(int n) { Item it; Item *p = &it; (void)n; return (int)sizeof(*p) * 2; }
int count_rowid(void) { return (int)(sizeof(azRowid) / sizeof(azRowid[0])); }
int count_hard(void) { return (int)(sizeof(aHard) / sizeof(aHard[0])); }
int size_local_array(int k) { int loc[] = { 4, 5, 6, 7, 8, 9 }; (void)loc; return (int)sizeof(loc) + k; }
int off_salt(void) { return (int)AF_OFFSETOF(Hdr, aSalt); }
int off_item2(void) { return (int)AF_OFFSETOF(Hdr, aItem[2].rScore); }
int off_sub_form(void) { return (int)AF_OFFSETOF2(Hdr, iChange); }
int off_sqlite_form(void) { return (int)AF_SQLITE_OFFSETOF(Hdr, aItem[1]); }
int off_int_scaled(void) { return (int)AF_INTOFF(Hdr, iChange); }
int size_hdr_items(void) { return (int)sizeof(((Hdr *)0)->aItem); }

/* CASES
size_item()
size_cmd()
size_deref(1)
count_rowid()
count_hard()
size_local_array(3)
off_salt()
off_item2()
off_sub_form()
off_sqlite_form()
off_int_scaled() REFUSE-OK
size_hdr_items() REFUSE-OK
*/
