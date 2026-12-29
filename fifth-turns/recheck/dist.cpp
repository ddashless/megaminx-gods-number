#include "space.h"
static void run(const char*n,int A,int B,int c0=-1,int c1=-1){Space S(A,B,c0,c1);double t=omp_get_wtime();
 for(u64 i=0;i<S.E.N;i+=1+S.E.N/9973){u8 p[16];u32 f;S.E.unrank(i,p,f);assert(S.E.rank(p,f)==i);}
 S.tables();vector<u8>D;vector<u64>c;int m=bfs(S,D,c);
 printf("%s %03x>%03x N=%llu (E %llu C %llu) max %d :",n,A,B,(unsigned long long)S.N,(unsigned long long)S.E.N,(unsigned long long)S.C.N,m);
 for(u64 x:c)printf(" %llu",(unsigned long long)x);printf("  [%.0fs]\n",omp_get_wtime()-t);fflush(stdout);}
int main(int c,char**v){FIFTH=true;
 run("9-8",0x1ff,0x0ff);run("7-6",0x07f,0x03f);run("6-5",0x03f,0x01f);run("8-7",0x0ff,0x07f);run("5-4",0x01f,0x00f);
 run("4-3",0x00f,0x007);run("12-9",0xfff,0x1ff);
 if(c>1)run("3-2f",0x007,0x003,0,1);}
