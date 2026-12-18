using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;
using System.Diagnostics;
using T=Motor.Tile;
using G=Motor.Group;
using Set=System.Collections.Generic.HashSet<Motor.Tile>;

struct Pt : IEquatable<Pt> {
 public long x,y;
 public Pt(long a,long b){x=a;y=b;}
 public static Pt operator+(Pt a,Pt b){return new Pt(a.x+b.x,a.y+b.y);}
 public static Pt operator-(Pt a,Pt b){return new Pt(a.x-b.x,a.y-b.y);}
 public static Pt operator*(Pt a,long b){return new Pt(a.x*b,a.y*b);}
 public bool Equals(Pt a){return x==a.x&&y==a.y;}
 public override bool Equals(object a){return a is Pt && Equals((Pt)a);}
 public override int GetHashCode(){unchecked{return ((int)x*73+(int)(x>>23))*197+(int)y+(int)(y>>23)*17;}}
 public override string ToString(){return x+" "+y;}
}
class Motor{
 const long D=1L<<38;
 static Pt[] z=new Pt[80];
 static Pt Z(int k){if(k< -16 || k>23)throw new Exception("Precision "+k);return z[30+k];}
 static Pt O=new Pt(0,0),B=new Pt(141*D,0),A=new Pt(48*D,180*D),U=new Pt(61*D,0);
 static bool Inside(Pt p){return p.y>=0&&180*p.x>=48*p.y&&180*p.x+93*p.y<=180*141*D;}
 static bool Left(Pt a,Pt b,Pt p){
  long dx=b.x-a.x,dy=b.y-a.y,x=p.x-a.x,y=p.y-a.y;
  double h=(double)dx*y-(double)dy*x;
  if(h>1e13)return true;if(h< -1e13)return false;
  return (decimal)dx*y>(decimal)dy*x;
 }
 static bool Sep(T a,T b){
  Pt x=a.v[2];
  for(int l=0;l<3;l++){Pt y=a.v[l];
   if(!Left(x,y,b.v[0])&&!Left(x,y,b.v[1])&&!Left(x,y,b.v[2]))return true;
   x=y;
  }return false;
 }
 static bool Cross(T a,T b){
  return a.x<b.X&&b.x<a.X&&a.y<b.Y&&b.y<a.Y&&!Sep(a,b)&&!Sep(b,a);
 }
 public class Tile{
  public int id,h,j,s,level=-1;
  public Pt[] v;public int[] k;
  public long x,X,y,Y;public bool bad;
  public List<G> groups;public List<Tree> known=new List<Tree>();
  public List<T> duo=new List<T>();
  public int rank;
  public Tile(int id,Pt[] v,int[] k,int h,int j,int s){
   this.id=id;this.v=v;this.k=k;this.h=h;this.j=j;this.s=s;
   x=X=v[0].x;y=Y=v[0].y;
   foreach(Pt p in v){x=Math.Min(x,p.x);X=Math.Max(X,p.x);y=Math.Min(y,p.y);Y=Math.Max(Y,p.y);}
   rank=(Y%D==0?0:4)+(j==1?0:1);
  }
  public override string ToString(){return id+" "+h+" "+j+" "+s+" "+v[0];}
 }
 public class Group{
  public T a,b;public int tag,dir;public T[] all;public Pt p;
  public Group(T a,T b,Pt p,IEnumerable<T> ts){
   this.a=a;this.b=b;this.p=p;this.all=ts.OrderBy(t=>t.rank).ToArray();
  }
 }
 static List<T> fixeds=new List<T>(),tiles=new List<T>(),chosen=new List<T>();
 static Dictionary<Tuple<Pt,int>,T> index=new Dictionary<Tuple<Pt,int>,T>();
 static Dictionary<Tuple<Pt,int>,List<T>> opts=new Dictionary<Tuple<Pt,int>,List<T>>();
 static Dictionary<Pt,int> right=new Dictionary<Pt,int>(),left=new Dictionary<Pt,int>(),seam=new Dictionary<Pt,int>();
 static int t0,stop,xmin,ymax,xmax,mode;static bool isC;
 static bool Legal(int n){return n>=0 && n>=15*((-n)&3);}
 static bool Border(Pt[] v,int[] ks,int s){
  for(int a=0;a<3;a++){
   Pt p=v[a],q=v[(a+1)%3];int k=ks[a];
   if(p.y==0&&!baseSet.Contains(p))return false;
   if(180*p.x+93*p.y==180*141*D&&!right.ContainsKey(p))return false;
   if(180*p.x==48*p.y&&!left.ContainsKey(p))return false;
   if(s<0&&k==1&&4*(p.x-U.x)==15*p.y&&p.x>=U.x&&4*p.y<stop*D){
    int i,j;if(!seam.TryGetValue(p,out i)||!seam.TryGetValue(q,out j))return false;
    if(t0>0&&i<t0&&j>t0)return false;
   }

  }return true;
 }
 static int Len(Pt p,Pt q){
  double x=(double)(p.x-q.x)/D,y=(double)(p.y-q.y)/D;
  return (int)Math.Round(Math.Sqrt(x*x+y*y+x*y/4));
 }
 static HashSet<Pt> baseSet=new HashSet<Pt>();
 static T Get(Pt p,int h,int j,int s){
  if(j< -16||j+3>23)throw new TimeoutException();
  var key=Tuple.Create(p,(j*2+h)*2+(s+1)/2);T t;
  if(index.TryGetValue(key,out t))return t;
  int[] k={j,j+2-h,j+3};
  Pt[] v={p,p+Z(j)*(s*(h==0?16:4)),p-Z(j+3)*(s*(h==0?4:16))};
  if(!Inside(v[0])||!Inside(v[1])||!Inside(v[2])||!Border(v,k,s))return null;
  t=new T(tiles.Count,v,k,h,j,s);
  tiles.Add(t);index[key]=t;
  foreach(T b in fixeds)if(Cross(t,b)){t.bad=true;break;}
  return t;
 }
 static List<T> Options(Pt p,int k,int w){
  var key=Tuple.Create(p,k*2+(w+1)/2);List<T> r;
  if(opts.TryGetValue(key,out r))return r;
  r=new List<T>(12);
  for(int h=0;h<2;h++)for(int l=0;l<3;l++)for(int s=-1;s<=1;s+=2){
    int j=k-(l==0?0:l==1?2-h:3),q=(l+(w<0?1:0))%3;
    if(j< -16||j+3>23)throw new TimeoutException();
    Pt o=q==0?p:q==1?p-Z(j)*(s*(h==0?16:4)):p+Z(j+3)*(s*(h==0?4:16));
    T t=Get(o,h,j,s);if(t!=null&&!t.bad)r.Add(t);
  }
  opts[key]=r;return r;
 }
 static bool near(Pt p){return p.y<=D*ymax&&p.x>=D*xmin&&p.x<=D*xmax;}
 static bool wall(Pt p,int k,int w){
  return (w==1&&(p.Equals(O)&&k==3||p.Equals(B)&&k==0||p.Equals(A)&&k==6))||
   (w==-1&&(p.Equals(O)&&k==6||p.Equals(B)&&k==3||p.Equals(A)&&k==0));
 }
 static List<G> Groups(T a){
  if(a.groups!=null)return a.groups;
  var gs=a.groups=new List<G>();
  for(int i=0;i<3;i++)for(int u=0;u<=1;u++){
   Pt p=a.v[(i+u)%3];int k=a.k[i],w=1-2*u;
   if(!near(p)||k< -12||k>18||wall(p,k,w))continue;
   bool forward=(k==1&&w==-1&&a.s==-1&&seam.ContainsKey(p)&&seam[p]<stop);
   var L=Options(p,k,-w).Where(b=>!Cross(a,b)&&(!forward||b.s==-1));
   if(!L.Any(b=>b.level==0))gs.Add(new G(a,null,p,L){tag=2*i+u});
  }
  return gs;
 }
 static void Pair(T a,T b,List<G> gs){
  if(a.X<b.x||a.x>b.X||a.Y<b.y||a.y>b.Y)return;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(a.v[i].Equals(b.v[j])){
   Pt p=a.v[i];if(!near(p))continue;
   for(int q=0;q<2;q++){
    int k=a.k[(i+3-q)%3],w=1-2*q;
    if(k!=b.k[(j+3-q)%3]||k< -12||k>18||wall(p,k,w))continue;
    for(int s=-1;s<=1;s+=2){
     var L=Options(p,k,-w).Where(c=>c.s==s&&!Cross(a,c)&&!Cross(b,c));
     if(!L.Any(c=>c.level==0))gs.Add(new G(a,b,p,L){tag=2*((i+3-q)%3)+q,dir=s});
    }
   }
  }
 }
static long nodes=0,jumps=0;static int depth=0,limit;
 static Stopwatch sw=Stopwatch.StartNew();
 static bool Block(T x,Set why){
  if(x.bad)return true;
  foreach(T b in x.duo)if(b.level>=0){why.Add(b);return true;}
  for(int j=0;j<chosen.Count;j++){
   T a=chosen[j];if(Cross(a,x)){why.Add(a);return true;}
  }
  return false;
 }
 static long hits=0;
 static Tree Recall(T t){
   for(int i=t.known.Count-1;i>=0;i--){
      Tree r=t.known[i];bool ok=true;
      foreach(T b in r.why)if(b!=t&&b.level<0){ok=false;break;}
      if(ok){hits++;return r;}
   }
   return null;
 }
 static void Record(Tree root,Set why){
   root.why=why.ToArray();
   if(why.Count>11||why.Count<1)return;
   foreach(T t in root.why)if(t.known.Count<100)t.known.Add(root);
 }
 static void append(T x,Set why){if(x!=null&&x.level>0)why.Add(x);}
 public class Tree{
   public G g;public int uid=-1;
   public List<KeyValuePair<T,Tree>> ls=new List<KeyValuePair<T,Tree>>();
   public T[] why;
   public Tree(G g){this.g=g;}
   public void walk(List<int> outp){
    if(uid>=0)return;
    foreach(var ch in ls)ch.Value.walk(outp);
    uid=counter++;
    outp.Add(g.a.id);outp.Add(g.b==null?-1:g.b.id);outp.Add(g.tag);outp.Add(g.dir);
    used.Add(g.a.id);if(g.b!=null)used.Add(g.b.id);
    outp.Add(why.Length);
    foreach(var dep in why){used.Add(dep.id);outp.Add(dep.id);}
    outp.Add(ls.Count);
    foreach(var ch in ls){outp.Add(ch.Key.id);used.Add(ch.Key.id);outp.Add(ch.Value.uid);}
   }
 }
 static int counter=0;
 static HashSet<int> used=new HashSet<int>();
 static Set DFS(List<G> gs,out Tree root){
  root=null;
  nodes++;int n=chosen.Count;
  if(nodes>limit)throw new TimeoutException(); if((nodes&2047)==0){
   if(tiles.Count>500000)throw new TimeoutException();
  }
  if(n>depth)depth=n;
  G best=null;long score=long.MaxValue;
  Set tmp=new Set();List<T> current=new List<T>(12),good=new List<T>(12);
  Set why=new Set();
  for(int j=gs.Count-1;j>=0;j--){
   G g=gs[j];bool active=false;
   foreach(T opt in g.all)if(opt.level>=0){active=true;break;}
   if(active)continue;
   tmp.Clear();current.Clear();
   foreach(T opt in g.all)if(!Block(opt,tmp))current.Add(opt);
   if(current.Count==0){
    append(g.a,tmp);append(g.b,tmp);
    root=new Tree(g);Record(root,tmp);return tmp;
   }
   long priority=current.Count*100000L+(g.p.y/D)*160+(mode==1?-g.p.x/D:g.p.x/D);
   if(mode==3)priority=g.p.y/(4*D)*5000+current.Count*200-g.p.x/D;
   if(mode==2)priority=g.p.y/(4*D)*5000+current.Count*200+g.p.x/D;
   if(mode>=4){
     long y=g.p.y/D,x=g.p.x/D;
     long dist=(x-mode)*(x-mode)+(y-22)*(y-22);
     priority=current.Count*120+dist;
   }
   if(priority<score){
    best=g;score=priority;
    var u=why;why=tmp;tmp=u;var v=good;good=current;current=v;
    if(good.Count==1)break;
   }
  }
  if(best==null){
   File.WriteAllLines(prefix+".txt",fixeds.Concat(chosen).Select(q=>q.ToString()).ToArray());throw new ApplicationException("found");
  }
  append(best.a,why);append(best.b,why);
  root=new Tree(best);
  foreach(T t in good){
   Tree remembered=Recall(t);
   if(remembered!=null){
    foreach(T b in remembered.why)if(b!=t)why.Add(b);
    root.ls.Add(new KeyValuePair<T,Tree>(t,remembered));continue;
   }
   int len=gs.Count;
   gs.AddRange(Groups(t));
   foreach(T a in fixeds)Pair(t,a,gs);
   foreach(T a in chosen)Pair(t,a,gs);
   t.level=n+1;chosen.Add(t);
   Tree ch;Set res=DFS(gs,out ch);
   if(!res.Remove(t)){root=ch;jumps++;chosen.RemoveAt(n);t.level=-1;gs.RemoveRange(len,gs.Count-len);return res;}
   chosen.RemoveAt(n);t.level=-1;gs.RemoveRange(len,gs.Count-len);
   root.ls.Add(new KeyValuePair<T,Tree>(t,ch));why.UnionWith(res);
  }
  
  Record(root,why);return why;
 }
 static string prefix;
 static void Main(string[] args){
  string code=args[0];isC=code[0]=='c';t0=int.Parse(code.Substring(1));stop=t0==0?60:75;
  xmin=int.Parse(args[1]);xmax=int.Parse(args[2]);ymax=int.Parse(args[3]);limit=int.Parse(args[4]);mode=int.Parse(args[5]);
  prefix="rama_"+string.Join("_",args);
  z[33]=new Pt(D,0);z[34]=new Pt(0,D);
  for(int i=1;i<=19;i++){
    Pt u=z[34-i],v=z[33+i];
    if(u.x%4!=0||u.y%4!=0||v.x%4!=0||v.y%4!=0)throw new Exception();
    z[33-i]=new Pt(u.x/4,u.y/4)-z[35-i];
    z[34+i]=new Pt(v.x/4,v.y/4)-z[32+i];
  }
  foreach(int b in new int[]{0,4,8,12,16,31,46,61,77,93,109,125,129,133,137,141})baseSet.Add(new Pt(b*D,0));
  for(int j=0;j<=192;j++){
    if(Legal(j)&&Legal(192-j)){right[B+Z(0)*j]=j;left[O-Z(6)*j]=j;}
    if(j<=stop&&(t0==0?j%4==0:j<=t0&&j%4==0||j>=t0+15&&(j-15)%4==0))seam[U-Z(1)*j]=j;
  }
  foreach(string line in File.ReadAllLines((isC?"c":"a")+(t0>0?"cr":"fin")+".txt")){
    long[] x=line.Split(' ').Select(long.Parse).ToArray();
    T a=Get(new Pt(x[3]*D/256,x[4]*D/256),(int)x[0],(int)x[1],(int)x[2]);if(a==null||a.bad)throw new Exception("Seed "+line);
    fixeds.Add(a);a.level=0;
  }
  var gs=new List<G>();
  foreach(T a in fixeds){
    gs.AddRange(Groups(a));foreach(T b in fixeds)if(b.id<a.id)Pair(a,b,gs);
  }
  var branches=File.ReadAllLines("extra44.in").Select(line=>line.Split(' ').Select(long.Parse).ToArray()).Select(x=>Get(new Pt(x[3]*D/65536,x[4]*D/65536),(int)x[0],(int)x[1],(int)x[2])).ToArray();
  var excluded=new List<int[]>();
  foreach(string key in File.ReadLines(args[6])){
    string w="CCxxxyxxxx";
    var ids=key.Select((ch,i)=>ch=='-'?-1:2*i+(int)(ch-'0')).Where(id=>id>=0).ToArray();
    if(excluded.Any(p=>p.All(i=>ids.Contains(i))))continue;
    List<G> extra=new List<G>(gs);nodes=0;
    foreach(T q in tiles)q.known.Clear();
    hits=0;counter=0;string status="D";
    try{
      int t=0;
      foreach(char letter in w){
        Pt p=U-Z(1)*t;
        int idx="axbycC".IndexOf(letter);
        int l=new int[]{4,4,15,15,16,16}[idx],ang=new int[]{15,16,4,16,4,15}[idx];
        T found=null;
        foreach(T a in Options(p,1,1)){
         if(a.s!=-1)continue;
         int i=Array.IndexOf(a.v,p);
         if(Len(p,a.v[(i+1)%3])!=l||Len(a.v[(i+1)%3],a.v[(i+2)%3])!=ang)continue;
         if(found!=null)throw new Exception("twice");
         found=a;
        }
        if(found==null||chosen.Any(b=>Cross(b,found)))throw new InvalidOperationException();
        extra.AddRange(Groups(found));
        foreach(T b in fixeds)Pair(found,b,extra);
        foreach(T b in chosen)Pair(found,b,extra);
        chosen.Add(found);found.level=chosen.Count;t+=l;
      }
      if(t!=stop)throw new Exception("word");
      foreach(int k in ids){
         T found=branches[k];
         if(found==null||chosen.Any(b=>Cross(b,found)))throw new InvalidOperationException();
         extra.AddRange(Groups(found));
         foreach(T b in fixeds)Pair(found,b,extra);
         foreach(T b in chosen)Pair(found,b,extra);
         chosen.Add(found);found.level=chosen.Count;
      }
      prefix="model"+key;
      Tree proof;DFS(extra,out proof);
      var need=ids.Where(i=>proof.why.Contains(branches[i])).ToArray();
      excluded.Add(need);
      var outp=new List<int>();proof.walk(outp);
      status="X "+string.Join(" ",outp);
    }
    catch(InvalidOperationException){status="D";}
    catch(TimeoutException){status="T";}
    catch(ApplicationException){status="P";}
    foreach(T a in chosen)a.level=-1;
    chosen.Clear();
    Console.WriteLine(key+" "+nodes+" "+status);Console.Error.WriteLine(key+" n="+nodes+" cache="+hits+" tiles="+tiles.Count+" proof="+counter+" secs="+sw.Elapsed.TotalSeconds);
  }
  foreach(int i in used)Console.WriteLine("@ "+tiles[i]);
 }
}
