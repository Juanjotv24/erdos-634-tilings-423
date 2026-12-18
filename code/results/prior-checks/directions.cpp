#include <bits/stdc++.h>
using namespace std;
using I=long long;
using J=__int128_t;
struct P{
 I x,y;
 bool operator==(P p)const{return x==p.x&&y==p.y;}
 bool operator<(P p)const{return tie(x,y)<tie(p.x,p.y);}
 P operator+(P p)const{return {x+p.x,y+p.y};}
 P operator-(P p)const{return {x-p.x,y-p.y};}
 P operator*(I d)const{return {x*d,y*d};}
 P primitive()const{I g=gcd(x,y);assert(g);return {x/g,y/g};}
};
struct Hash{size_t operator()(P p)const{return (uint64_t)p.x*0x9e3779b185ebca87ULL+(uint64_t)p.y*0xc2b2ae3d27d4eb4fULL;}};
J det(P a,P b){return J(a.x)*b.y-J(a.y)*b.x;}
bool half(P p){return p.y<0||(!p.y&&p.x<0);}
bool cmp(P a,P b){return half(a)!=half(b)?half(a)<half(b):det(a,b)>0;}
using T=array<P,3>;
using A=array<int,3>;
int main(int argc,char**argv){
 if(argc!=6)return 2;
 int e=atoi(argv[1]),f=atoi(argv[2]),t=atoi(argv[3]),lo=atoi(argv[4]),hi=atoi(argv[5]);
 assert(0<e&&e<f&&f<=6&&t>=1&&t<=5&&gcd(e,f)==1&&lo<=0&&hi>=6&&lo>=-3&&hi<=9);
 int a=e*f,b=f*f-e*e,c=f*f,D=c*c*c;
 P mem[14];P* z=mem+3;z[3]={D,0};z[4]={0,D};
 auto rec=[&](P x,P y){assert(x.x%f==0&&x.y%f==0);return P{x.x/f,x.y/f}*e-y;};
 for(int i=5;i<=hi;i++)z[i]=rec(z[i-1],z[i-2]);
 for(int i=2;i>=lo;i--)z[i]=rec(z[i+1],z[i+2]);
 P O{0,0};T V{O,z[3]*(t*e*(2*c+b)),z[6]*(-t*f*c)};
 vector<T> proto;set<P> steps,rayset;
 for(int m=0;m<2*(hi-lo-2);m++){
  int i=lo+m/2,l=m%2?a:c,r=m%2?c:a;
  P X=z[i]*l,Y=z[i+(m%2?1:2)]*b,Z=z[i+3]*r;
  assert(X+Y+Z==O&&det(X,Y)>0);
  for(int s:{1,-1}){
   proto.push_back({O,X*s,Z*(-s)});
   for(P p:{X*s,Y*s,Z*s})steps.insert(p),rayset.insert(p.primitive());
  }
 }
 vector<P> rays(rayset.begin(),rayset.end()),heights;
 sort(rays.begin(),rays.end(),cmp);
 for(int i=0;i<int(rays.size());i++)heights.push_back(rays[i]+rays[(i+1)%rays.size()]);
 auto inside=[&](P p){for(int i=0;i<3;i++)if(det(V[(i+1)%3]-V[i],p-V[i])<0)return false;return true;};
 auto start=[&](P h){return *min_element(V.begin(),V.end(),[&](P x,P y){return det(h,x)<det(h,y);});};
 unordered_set<P,Hash> pool;
 
 struct Cut{P d;I base,g;vector<char> good;};
 vector<Cut> cuts;
 for(P d:rays){
  I base=(I)det(d,start(d)),top=base,g=0;
  for(P p:V)top=max(top,(I)det(d,p));
  for(P p:steps)g=gcd(g,(I)det(d,p));
  I maxval=(top-base)/g;
  if(maxval>20000000)continue;
  vector<char> good(maxval+1);good[0]=1;
  for(P p:steps){
   I v=(I)det(d,p)/g;
   if(v>0)for(I j=v;j<=maxval;j++)if(good[j-v])good[j]=1;
  }
  cuts.push_back({d,base,g,move(good)});
 }
 auto allow=[&](P p){
  if(!inside(p))return false;
  for(auto &t:cuts){
   I v=(I)det(t.d,p)-t.base;
   if(v%t.g||!t.good[v/t.g])return false;
  }
  return true;
 };
 bool first=true;
 for(P h:heights){
  vector<P> q{start(h)};unordered_set<P,Hash> u{q[0]};vector<P> st;
  for(P d:steps)if(det(h,d)>0)st.push_back(d);
  for(size_t i=0;i<q.size();i++)for(P v:st){if(q.size()>3000000){cout<<"LIMIT"<<endl;return 0;}
   P p=q[i]+v;
   if((first?allow(p):pool.count(p))&&u.insert(p).second)q.push_back(p);
  }
  for(P p:V)if(!u.count(p)){cout<<"NO: unreachable vertex\n";return 0;}
  first=false;pool.swap(u);
 }
 vector<P> pts(pool.begin(),pool.end());sort(pts.begin(),pts.end());int n=pts.size();
 unordered_map<P,int,Hash> id;
 for(int i=0;i<n;i++)id[pts[i]]=i;
 vector<A> F{{id.at(V[0]),id.at(V[2]),id.at(V[1])}};
 for(int i=0;i<n;i++)for(T w:proto){
  auto j=id.find(pts[i]+w[1]),k=id.find(pts[i]+w[2]);
  if(j!=id.end()&&k!=id.end())F.push_back({i,j->second,k->second});
 }
 cout<<"vertices "<<n<<" candidates "<<F.size()-1<<endl;
 if(F.size()>3000000){cout<<"LIMIT"<<endl;return 0;} int L=rays.size()/2;
 map<P,int> axis;
 for(int i=0;i<2*L;i++)axis[rays[i]]=i%L;
 vector<array<int,6>> rows(F.size());
 vector<vector<int>> inc(n*L*2);
 vector<int> cnt(n*L*2);
 for(int i=0;i<int(F.size());i++)for(int j=0;j<3;j++){
   int u=F[i][j],v=F[i][(j+1)%3],h=axis.at((pts[v]-pts[u]).primitive());
   rows[i][2*j]=2*(L*u+h);rows[i][2*j+1]=2*(L*v+h)+1;
 }
 for(int i=0;i<int(F.size());i++)for(int j:rows[i])inc[j].push_back(i),cnt[j]++;
 vector<char> live(F.size(),1);vector<int> del;
 auto drop=[&](int i){if(live[i])live[i]=0,del.push_back(i);};
 for(int j=0;j<int(cnt.size());j++)if(!cnt[j])for(int i:inc[j^1])drop(i);
 size_t cur=0;
 while(1){
  for(;cur<del.size();cur++)for(int j:rows[del[cur]])if(--cnt[j]==0)for(int i:inc[j^1])drop(i);
  if(!live[0]){cout<<"NO: boundary eliminated"<<endl;return 0;}
  cout<<"remaining "<<F.size()-1-cur<<endl;
  vector<vector<int>> adj(n);
  for(int i=1;i<int(F.size());i++)if(live[i])for(int u:F[i])for(int v:F[i])if(u!=v)adj[u].push_back(v);
  vector<char> ok(n,1);
  for(P h:heights){
   vector<char> r(n,0);vector<int> q{id.at(start(h))};r[q[0]]=1;
   for(size_t i=0;i<q.size();i++){
    int u=q[i];for(int v:adj[u])if(!r[v]&&ok[v]&&det(h,pts[v]-pts[u])>0)r[v]=1,q.push_back(v);
   }
   for(int u:F[0])if(!r[u]){cout<<"NO: disconnected vertex"<<endl;return 0;}
   ok.swap(r);
  }
  for(int i=1;i<int(F.size());i++)if(live[i])for(int u:F[i])if(!ok[u])drop(i);
  if(del.size()==cur)break;
 }
 cout<<"INCONCLUSIVE"<<endl;
 if(getenv("MATRIX")){
   ofstream out(getenv("MATRIX"));
   for(int i=0;i<int(F.size());i++)if(live[i]){
    for(int q:rows[i])out<<q<<" ";
    for(int q:F[i])out<<pts[q].x<<" "<<pts[q].y<<" ";
    out<<"\n";
   }
 }
}
