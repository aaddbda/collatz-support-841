#include <algorithm>
#include <vector>
#include <iostream>
#include <cmath>
#include <cassert>
using namespace std;
using i64=long long;
constexpr i64 B=100000000;
int main(int argc,char**argv){
 assert(argc==7);
 int k=atoi(argv[1]),cap=atoi(argv[2]),s=atoi(argv[3]),steps=atoi(argv[4]),p=atoi(argv[5]),r=atoi(argv[6]);
 assert(k>=6&&k<=14&&cap<=100&&cap>=0&&s>=800&&s<=900&&p>=1&&r>=1);
 int m=1;for(int i=0;i<k;i++)m*=3;
 vector<int> a(m*(cap+1),B),b(a.size());
 for(int x=0;x<m;x+=3)fill_n(&a[x*(cap+1)],cap+1,0);
 vector<i64>w(25);for(int t=1;t<=24;t++){cin>>w[t];assert(w[t]>0&&w[t]<2*B);}
 for(int j=1;j<=steps;j++){
  i64 mn=1LL<<60,mx=-mn;
  int lo=B,hi=0;
#pragma omp parallel for reduction(min:mn,lo) reduction(max:mx,hi) schedule(static)
  for(int x=0;x<m;x++){
   if(x%3==0) continue;
   i64 z[101];fill_n(z,cap+1,1LL<<60);
   for(int y=x;y<3*m;y+=m){
    i64 tmp[101]={};
    for(int t=1+(x%3==1);t<=24;t+=2){
     int v=(((i64(y)<<t)-1)/3)%m;if(v%3==0)continue;
     auto u=&a[v*(cap+1)];int f=p-r*t;
     for(int d=0;d<=min(cap,cap-f);d++)tmp[d]+=w[t]*u[max(0,d+f)];
    }
    for(int d=0;d<=cap;d++)z[d]=min(z[d],tmp[d]);
   }
   for(int d=0;d<=cap;d++){
    int i=x*(cap+1)+d;
    auto gap=z[d]-B*a[i];mn=min(mn,gap);mx=max(mx,gap);
    b[i]=(z[d]+B/2)/B;hi=max(hi,b[i]);lo=min(lo,b[i]);
   }
  }
  if(j==steps||j%20==0||mn>0||mx<0)
   cout<<k<<" "<<cap<<" "<<s<<" "<<p<<" "<<r<<" iter "<<j<<" gap "<<mn<<" "<<mx<<" lo "<<lo<<" hi "<<hi<<endl;
  if(mn>0||mx<0){
   cout<<(mn>0?"LOWER":"NEGATIVE_ROUNDED_GAP")<<endl;
   for(int i=0;i<(int)a.size();i++)if(i/(cap+1)%3)assert(a[i]>=1&&a[i]<=B);
   FILE *o=fopen("labels.bin","wb");assert(o);assert(fwrite(a.data(),4,a.size(),o)==a.size());fclose(o);
   return 0;
  }
  assert(hi>0);
#pragma omp parallel for
  for(int i=0;i<(int)a.size();i++)a[i]=B*b[i]/hi;
 }
 return 1;
}
