// Prints the 12 face turns of stage.h in the numbering of Megaminx/Defs.lean.
#include "stage.h"
int main(){int c[60],e[60],ci[60],ei[60];
  for(int f=0;f<12;f++)for(int i=0;i<5;i++){int a=G.nb[f][i],b=G.nb[f][(i+1)%5];c[5*f+i]=G.cs(G.cid[f][a][b],f);e[5*f+i]=G.es(G.eid[f][a],f);}
  for(int p=0;p<60;p++){ci[c[p]]=p;ei[e[p]]=p;}
  printf("[");for(int f=0;f<12;f++){printf(f?", [":"[");for(int p=0;p<60;p++)printf("%d, ",ci[G.cp[f][1][c[p]]]);for(int p=0;p<60;p++)printf("%d%s",60+ei[G.ep[f][1][e[p]]],p<59?", ":"]");}puts("]");}
