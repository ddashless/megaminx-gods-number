// Megaminx from the dodecahedron: faces = icosahedron vertices, pieces = adjacent pairs / triples.
#pragma once
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint8_t u8; typedef uint32_t u32; typedef uint64_t u64;
struct Geo{
  int nb[12][5];            // neighbours of each face in cyclic order (counter-clockwise from outside)
  int es[30][2], cs[20][3]; // faces of each slot; facelet = slot*2+i / slot*3+i
  int eid[12][12], cid[12][12][12];
  u8 em[12][5][60], cm[12][5][60]; // facelet maps for face f, power p
  Geo(){
    double P[12][3]; const double g=(1+sqrt(5.0))/2, h=1/sqrt(5.0), r=2*h, pi=acos(-1.0); (void)g;
    P[0][0]=P[0][1]=0;P[0][2]=1; P[11][0]=P[11][1]=0;P[11][2]=-1;
    for(int i=0;i<5;i++){double a=2*pi*i/5,b=a+pi/5;
      P[1+i][0]=r*cos(a);P[1+i][1]=r*sin(a);P[1+i][2]=h; P[6+i][0]=r*cos(b);P[6+i][1]=r*sin(b);P[6+i][2]=-h;}
    auto dot=[&](int a,int b){return P[a][0]*P[b][0]+P[a][1]*P[b][1]+P[a][2]*P[b][2];};
    auto adj=[&](int a,int b){return a!=b&&dot(a,b)>0.3;};
    auto det=[&](int a,int b,int c){double*A=P[a],*B=P[b],*C=P[c];
      return A[0]*(B[1]*C[2]-B[2]*C[1])-A[1]*(B[0]*C[2]-B[2]*C[0])+A[2]*(B[0]*C[1]-B[1]*C[0]);};
    memset(eid,-1,sizeof eid);memset(cid,-1,sizeof cid);int ne=0,nc=0;
    for(int f=0;f<12;f++){int s=-1;for(int n=0;n<12;n++)if(adj(f,n)){s=n;break;}
      for(int i=0;i<5;i++){nb[f][i]=s;int t=-1;for(int n=0;n<12;n++)if(adj(f,n)&&adj(s,n)&&det(f,s,n)>0)t=n;assert(t>=0);s=t;}
      assert(s==nb[f][0]);}
    for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)if(adj(a,b)){es[ne][0]=a;es[ne][1]=b;eid[a][b]=ne*2;eid[b][a]=ne*2+1;ne++;}
    // corner facelets listed in counter-clockwise order so that twists add
    for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=a+1;c<12;c++)if(adj(a,b)&&adj(a,c)&&adj(b,c)&&det(a,b,c)>0){
      int v[3]={a,b,c};for(int i=0;i<3;i++){cs[nc][i]=v[i];cid[v[i]][v[(i+1)%3]][v[(i+2)%3]]=nc*3+i;}nc++;}
    assert(ne==30&&nc==20);
    for(int f=0;f<12;f++)for(int p=0;p<5;p++){
      for(int i=0;i<60;i++)em[f][p][i]=cm[f][p][i]=i;
      for(int i=0;i<5;i++){int n=nb[f][i],n2=nb[f][(i+1)%5],m=nb[f][(i+p)%5],m2=nb[f][(i+p+1)%5];
        em[f][p][eid[f][n]]=eid[f][m]; em[f][p][eid[n][f]]=eid[m][f];
        cm[f][p][cid[f][n][n2]]=cid[f][m][m2]; cm[f][p][cid[n][n2][f]]=cid[m][m2][f]; cm[f][p][cid[n2][f][n]]=cid[m2][f][m];}
    }
  }
  bool eTouch(int s,int mask)const{return (mask>>es[s][0]&1)||(mask>>es[s][1]&1);}
  bool cTouch(int s,int mask)const{return (mask>>cs[s][0]&1)||(mask>>cs[s][1]&1)||(mask>>cs[s][2]&1);}
};
static const Geo G;
