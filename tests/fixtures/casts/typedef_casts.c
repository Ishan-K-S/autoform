/* Spec 011 T074: casts to typedefs whose header is absent from the analysed tree resolve
   through stubs/sqlite-ext-types.json. The fixture declares nothing about jint/jlong/
   ClientData itself, so the frontend sees them as unknown names, exactly as in the JNI and
   Tcl sources; the native build gets the definitions from the compiler flags. */
#ifndef AF_NATIVE
#define AF_NATIVE 0
#endif
#if AF_NATIVE
typedef int jint;
typedef long long jlong;
typedef void *ClientData;
#endif
int narrow_to_jint(long long x) { return (int)(jint)x; }
long long widen_to_jlong(int x) { return (long long)((jlong)x * 3); }
int clientdata_roundtrip(int v) { int x = v; ClientData cd = (ClientData)&x; int *p = (int *)cd; return *p + 1; }

/* CASES
narrow_to_jint(5)
narrow_to_jint(4294967301)
widen_to_jlong(-7)
clientdata_roundtrip(41) REFUSE-OK
*/
