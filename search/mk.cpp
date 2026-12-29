#include "junc.h"
int main(int c,char**v){bool q=atoi(v[1]);vector<int> R{(int)strtol(v[2],0,16),(int)strtol(v[3],0,16)};Chain C(R,q,4);C.load(0);printf("%03x %03x %d %llu 1 %d |",R[0],R[1],q,(unsigned long long)(C.L[0]->S.Ne*C.L[0]->S.Nc),C.L[0]->M);for(u64 x:C.L[0]->cnt)printf(" %llu",(unsigned long long)x);puts("");}
