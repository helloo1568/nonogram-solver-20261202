// Exact line-constraint propagation with first-UIP conflict learning.
export function learn(text, limit=1800000, polarity=0){
 const [head,...s]=text.trim().split(/\r?\n/),[w,h]=head.split(/\s+/).map(Number), N=w*h,M=w+h;
 const a=s.map(x=>x.trim().split(/\s+/).map(Number).filter(Boolean));
 const lines=Array.from({length:M},(_,i)=>Int32Array.from({length:i<h?w:h},(_,j)=>i<h?i*w+j+1:j*w+i-h+1));
 const row=Int16Array.from({length:N+1},(_,i)=>Math.floor((i-1)/w)),col=Int16Array.from({length:N+1},(_,i)=>h+(i-1)%w);
 const board=new Int8Array(N+1), phase=new Int8Array(N+1),level=new Int32Array(N+1), seen=new Uint8Array(N+1);
 const act=new Float64Array(N+1), pr=[new Float32Array(N+1),new Float32Array(N+1)];
 const trails=[], cuts=[], why=[], watches=Array.from({length:2*N+2},()=>[]);
 const max=Math.max(w,h),stride=max+1;
 const msg=[new Float64Array(N+1),new Float64Array(N+1)], weights=new Float64Array(max+1);
 const F=new Float64Array(stride*stride), B=new Float64Array(stride*stride), cum=new Float64Array(stride);
 const pre=new Int16Array(stride), fill=new Int16Array(stride), empty=new Uint8Array(stride), cells=new Int8Array(stride);
 const todo=new Int16Array(M+1), waiting=new Uint8Array(M);
 let get=0,put=0,qi=0,work=0,conflicts=0,inc=1,decisions=0,stamp=0;
 const recent=[];
 function push(l){if(!waiting[l]){waiting[l]=1;todo[put]=l;put=(put+1)%todo.length;}}
 const ix=x=>x>0?x*2:-x*2+1, val=x=>x>0?board[x]:-board[-x];
 function assign(x,r){
  const i=Math.abs(x),c=x>0?1:-1;
  board[i]=phase[i]=c;level[i]=cuts.length;why[i]=r;trails.push(x);push(row[i]);push(col[i]);
 }
 function undo(d){
  if(cuts.length<=d)return;
  const b=cuts[d];for(let j=trails.length-1;j>=b;j--){const i=Math.abs(trails[j]);board[i]=0;why[i]=undefined;}
  trails.length=b;cuts.length=d;qi=Math.min(qi,b);
  waiting.fill(0);get=put=0;
 }
 const masks=a.map((blocks,l)=>{
  let i=0;const m=new Int32Array(10);
  const flag=(o,j)=>m[o+(j>>>5)]|=1<<(j&31);
  flag(6,0);
  for(let j=0;j<blocks.length;j++){
   let b=blocks[j];while(b--)flag(0,i++);
   if(j+1<blocks.length){flag(3,i++);flag(6,i);}
  }
  flag(6,i);m[9]=i;
  return m;
 });
 const ff=new Int32Array((max+1)*3),fNeg=new Uint8Array(max);
 function shrink(l,r,target=0){
  const ids=lines[l],n=ids.length,[p0,p1,p2,g0,g1,g2,t0,t1,t2,end]=masks[l];
  for(let i=0;i<n;i++){const v=ids[i];cells[i]=!level[v]?board[v]:0;fNeg[i]=0;}
  const pos=x=>l<h?(x-1)%w:Math.floor((x-1)/w);
  if(target)cells[pos(Math.abs(target))]=target>0?-1:1;
  for(const lit of r){if(lit===target)continue;const j=pos(Math.abs(lit));cells[j]=lit>0?-1:1;fNeg[j]=1;}
  let a=1,b=0,c=0;
  for(let i=0;i<n;i++){
   const u=i*3,x=cells[i];
   ff[u]=a;ff[u+1]=b;ff[u+2]=c;
   const s=(x>=0?a&p0:0)|(x<=0?a&g0:0), t=(x>=0?b&p1:0)|(x<=0?b&g1:0),v=(x>=0?c&p2:0)|(x<=0?c&g2:0);
   a=s<<1|(x<=0?a&t0:0);b=t<<1|s>>>31|(x<=0?b&t1:0);c=v<<1|t>>>31|(x<=0?c&t2:0);
  }
  const e=1<<(end&31),j=end>>>5;
  if((j===0?a:j===1?b:c)&e)return r;
  a=j===0?e:0;b=j===1?e:0;c=j===2?e:0;
  const out=target?[target]:[];
  for(let i=n-1;i>=0;i--){
   const s=a>>>1|b<<31,t=b>>>1|c<<31,v=c>>>1;
   const i3=i*3,f0=s&p0,f1=t&p1,f2=v&p2,e0=(s&g0)|(a&t0),e1=(t&g1)|(b&t1),e2=(v&g2)|(c&t2);
   let x=cells[i];
   if(fNeg[i]){
    const removable=x>0?((ff[i3]&e0)|(ff[i3+1]&e1)|(ff[i3+2]&e2))===0:((ff[i3]&f0)|(ff[i3+1]&f1)|(ff[i3+2]&f2))===0;
    if(removable)x=0;else out.push(-x*ids[i]);
   }
   a=(x>=0?f0:0)|(x<=0?e0:0);b=(x>=0?f1:0)|(x<=0?e1:0);c=(x>=0?f2:0)|(x<=0?e2:0);
  }
  return out;
 }
 function fast(l){
  work++;
  const ids=lines[l],n=ids.length,[p0,p1,p2,g0,g1,g2,t0,t1,t2,end]=masks[l];
  let a=1,b=0,c=0;
  for(let i=0;i<n;i++){
   const u=i*3,x=board[ids[i]];
   ff[u]=a;ff[u+1]=b;ff[u+2]=c;cells[i]=x;
   const s=(x>=0?a&p0:0)|(x<=0?a&g0:0), t=(x>=0?b&p1:0)|(x<=0?b&g1:0),v=(x>=0?c&p2:0)|(x<=0?c&g2:0);
   a=s<<1|(x<=0?a&t0:0);b=t<<1|s>>>31|(x<=0?b&t1:0);c=v<<1|t>>>31|(x<=0?c&t2:0);
  }
  const cause=()=>{const arr=[];for(let i=0;i<n;i++){const v=ids[i];if(cells[i]&&level[v])arr.push(-cells[i]*v);}return arr;};
  const e=1<<(end&31),j=end>>>5;
  if(!((j===0?a:j===1?b:c)&e)){const r=cause();r.line=l;return r;}
  a=j===0?e:0;b=j===1?e:0;c=j===2?e:0;
  let explanation;
  for(let i=n-1;i>=0;i--){
   const s=a>>>1|b<<31,t=b>>>1|c<<31,v=c>>>1;
   const x=cells[i],i3=i*3;
   const e0=x<=0?((s&g0)|(a&t0)):0,e1=x<=0?((t&g1)|(b&t1)):0,e2=x<=0?((v&g2)|(c&t2)):0;
   const f0=x>=0?s&p0:0,f1=x>=0?t&p1:0,f2=x>=0?v&p2:0;
   if(!x){
    const ef=(ff[i3]&e0)|(ff[i3+1]&e1)|(ff[i3+2]&e2), fp=(ff[i3]&f0)|(ff[i3+1]&f1)|(ff[i3+2]&f2);
    if(!ef||!fp){
     const v=fp?ids[i]:-ids[i];
     if(!explanation)explanation=cause();
     const r=[v,...explanation];r.line=l;assign(v,r);
    }
   }
   a=e0|f0;b=e1|f1;c=e2|f2;
  }
  return null;
 }
 function line(l, distribute=false, bias=false){
  work++;
  const ids=lines[l],n=ids.length,cl=a[l],k=cl.length, end=k*stride+n, space=end+1;
  F.fill(0,0,space);B.fill(0,0,space);F[0]=1;B[end]=1;
  for(let i=0;i<n;i++){const x=board[ids[i]];cells[i]=x;pre[i+1]=pre[i]+(x<0?1:0);}
  const side=+(l>=h), incoming=msg[1-side], outgoing=msg[side];
  if(bias){weights[0]=1;for(let i=0;i<n;i++)weights[i+1]=weights[i]*(cells[i]?1:Math.exp(incoming[ids[i]]));}
  const cause=()=>{const arr=[];for(let i=0;i<n;i++){const u=ids[i];if(cells[i]&&level[u])arr.push(-cells[i]*u);}return arr;};
  for(let j=0;j<=k;j++){
   const base=j*stride, z=cl[j]||0, sep=j+1<k?1:0, step=stride+z+sep, maxp=n-z-sep;
   for(let p=0;p<=n;p++){
    const f=F[base+p];if(!f)continue;
    if(p<n&&cells[p]<=0)F[base+p+1]+=f;
    if(j<k&&p<=maxp&&pre[p+z]===pre[p]&&(!sep||cells[p+z]<=0))F[base+p+step]+=f*(bias?weights[p+z]/weights[p]:1);
   }
  }
  const total=F[end];
  if(!total)return cause();
  fill.fill(0,0,n+1);empty.fill(0,0,n);if(distribute)cum.fill(0,0,n+1);
  for(let j=k;j>=0;j--){
   const base=j*stride,z=cl[j]||0,sep=j+1<k?1:0,step=stride+z+sep,maxp=n-z-sep;
   for(let p=n;p>=0;p--){
    const at=base+p;
    if(p<n&&cells[p]<=0){const b=B[at+1];B[at]+=b;if(b&&F[at])empty[p]=1;}
    if(j<k&&p<=maxp&&pre[p+z]===pre[p]&&(!sep||cells[p+z]<=0)){
     const b=B[at+step]*(bias?weights[p+z]/weights[p]:1);B[at]+=b;
     if(b&&F[at]){fill[p]++;fill[p+z]--;if(sep)empty[p+z]=1;if(distribute){const mass=b*F[at]/total;cum[p]+=mass;cum[p+z]-=mass;}}
    }
   }
  }
  let z=0, mass=0, explanation;
  for(let p=0;p<n;p++){
   z+=fill[p];if(distribute){
    mass+=cum[p];const q=Math.max(0,Math.min(1,mass));pr[side][ids[p]]=q;
    if(bias&&!cells[p]){
     const e=Math.max(1e-9,Math.min(1-1e-9,q)), v=ids[p], x=Math.log(e/(1-e))-incoming[v];
     outgoing[v]=.4*outgoing[v]+.6*Math.max(-3.4,Math.min(3.4,x));
    }
   }
   if(!cells[p]&&(!z||!empty[p])){
    if(!explanation)explanation=cause();
    const x=z?ids[p]:-ids[p], r=[x,...explanation];r.line=l;assign(x,r);
   }
  }
  return null;
 }
 function propagate(){
  while(qi<trails.length||get!==put){
   if(qi<trails.length){
    const bad=-trails[qi++], ws=watches[ix(bad)];
    for(let j=ws.length-1;j>=0;j--){
     const c=ws[j];if(c[0]===bad){c[0]=c[1];c[1]=bad;}
     if(val(c[0])>0)continue;
     let k=2;while(k<c.length&&val(c[k])<0)k++;
     if(k<c.length){c[1]=c[k];c[k]=bad;ws[j]=ws.at(-1);ws.pop();watches[ix(c[1])].push(c);}
     else if(val(c[0])<0)return c;
     else assign(c[0],c);
    }
   }else {
    const l=todo[get];get=(get+1)%todo.length;waiting[l]=0;const e=fast(l);
    if(e)return e;
   }
  }
  return null;
 }
 function analyze(c){
  const out=[0],touched=[];let count=0,i=trails.length-1,p=0;
  do{
   if(p&&c.line!==undefined)c=shrink(c.line,c,p);
   for(const x of c){
    const v=Math.abs(x);if(v===Math.abs(p)||seen[v]||!level[v])continue;
    seen[v]=1;touched.push(v);act[v]+=inc;
    if(level[v]===cuts.length)count++;else out.push(x);
   }
   if(!count)throw new Error("Missing conflict level");
   while(!seen[Math.abs(trails[i])])i--;
   p=trails[i--];count--;c=why[Math.abs(p)];
  }while(count);
  out[0]=-p;
  for(const v of touched)seen[v]=0;
  let j=1;for(let k=2;k<out.length;k++)if(level[Math.abs(out[k])]>level[Math.abs(out[j])])j=k;
  if(j!==1){const x=out[1];out[1]=out[j];out[j]=x;}
  return out;
 }
 for(let l=0;l<M;l++)push(l);
 let conflict=propagate(), next=120, epoch=1;
 const impact=new Float32Array(N+1);
 if(!conflict && polarity>=4){
  const pos=new Int8Array(N+1);
  let probed=new Uint8Array(N+1), count=0, rootwork=work, cursor=0;
  while(count<N&&work-rootwork<250000){
   const i=1+((cursor++*7919)%N);
   if(probed[i])break;probed[i]=1;count++;
   if(board[i])continue;
   const start=trails.length;
   let forced=0, incSize=0, capSize=1e8;
   pos.fill(0);
   let add=[];
   for(const sign of [1,-1]){
    cuts.push(start);assign(sign*i,null);
    const c=propagate();
    if(c){forced=-sign*i;undo(0);break;}
    incSize+=trails.length-start;capSize=Math.min(capSize,trails.length-start);
    for(let j=start+1;j<trails.length;j++){
     const t=trails[j],u=Math.abs(t);
     if(sign===1)pos[u]=Math.sign(t);
     else if(pos[u]===Math.sign(t))add.push(t);
     if(j<start+30&&u>i) {
      const cl=[-sign*i,t];
      watches[ix(cl[0])].push(cl);watches[ix(cl[1])].push(cl);
     }
    }
    undo(0);
   }
   impact[i]=Math.log(1+capSize)*.18+Math.log(1+incSize)*.07;
   if(forced){assign(forced,null);conflict=propagate();}
   else if(add.length){
    for(const x of add)if(!val(x))assign(x,null);
    conflict=propagate();
   }
   if(conflict)break;
  }
 }

 while(work<=limit){
  if(conflict){
   if(!cuts.length||!conflict.length)break;
   if(conflict.line!==undefined)conflict=shrink(conflict.line,conflict);
   let top=0;for(const lit of conflict)top=Math.max(top,level[Math.abs(lit)]);
   if(!top)break;
   if(top<cuts.length)undo(top);
   conflicts++;const c=analyze(conflict), back=c.length>1?level[Math.abs(c[1])]:0;
   if(!c.length)break;
   undo(back);
   if(c.length>1){
    watches[ix(c[0])].push(c);watches[ix(c[1])].push(c);
    if(c.length>3){c.lbd=new Set(c.map(x=>level[Math.abs(x)])).size;recent.push(c);}
   }
   if(recent.length>=2400&&conflicts%2000===0){
    const remove=new Set(recent.splice(0,Math.floor(recent.length*.5)).filter(x=>x.lbd>4));
    for(const ws of watches){let j=0;for(const cl of ws)if(!remove.has(cl))ws[j++]=cl;ws.length=j;}
   }
   assign(c[0],c);inc*=1.035;
   if(inc>1e70){inc*=1e-65;for(let i=1;i<=N;i++)act[i]*=1e-65;}
   conflict=propagate();continue;
  }
  if(trails.length===N){
   let grid='';for(let i=1;i<=N;i++){grid+=board[i]>0?'#':'.';if(i%w===0)grid+='\n';}
   return {grid,work,decisions,conflicts};
  }
  if(conflicts>=next){undo(0);next+=120+Math.floor(40*Math.sqrt(++epoch));}
  if(!decisions||decisions-stamp>=36){
   stamp=decisions;
   const bp=polarity===2||polarity===3||polarity===5;
   const steps=!decisions&&bp?7:bp?2:1;
   for(let s=0;s<steps&&!conflict;s++)for(let l=0;l<M;l++){conflict=line(l,true,bp);if(conflict)break;}
   if(conflict||qi<trails.length){if(!conflict)conflict=propagate();continue;}
  }
  let v=0,best=-Infinity,pref=0;
  for(let i=1;i<=N;i++)if(!board[i]){
   const r=pr[0][i],c=pr[1][i],x=r*c,y=(1-r)*(1-c);
   const p=polarity===2||polarity===3||polarity===5?1/(1+Math.exp(-msg[0][i]-msg[1][i])):x+y>0?x/(x+y):.5;
   const colx=(i-1)%w;
   const adj=(colx>0&&board[i-1]?1:0)+(colx<w-1&&board[i+1]?1:0)+(i>w&&board[i-w]?1:0)+(i+w<=N&&board[i+w]?1:0);
   const score=act[i]/inc+Math.abs(p-.5)*(polarity===3?1.25:.60)+adj*(polarity===6?.17:.080)+Math.abs(r-c)*.11+impact[i]*(polarity===6?.52:.30);
   if(score>best){best=score;v=i;pref=p>=.5?1:-1;}
  }
  decisions++;cuts.push(trails.length);assign(v*((polarity===1&&epoch%2===0||polarity===3&&act[v]/inc<.2)?pref:(phase[v]||pref)),null);
  conflict=propagate();
 }
 return {grid:null,work,decisions,conflicts,root:trails.slice(0,cuts.length?cuts[0]:trails.length)};
}
