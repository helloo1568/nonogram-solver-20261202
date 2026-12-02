import {root as rootUnits} from './root.ts';
// A run's start is encoded by monotone "starts no later than p" thresholds.
function encode(text){
 const [head,...lines]=text.trim().split(/\r?\n/),[w,h]=head.split(/\s+/).map(Number);
 let count=w*h, clauses=[];
 const negate=v=>v^1, T=0,F=1;
 const add=(...raw)=>{
  const s=[];for(const x of raw){if(x===T||s.includes(x^1))return;if(x!==F&&!s.includes(x))s.push(x);}
  clauses.push(s);
 };
 for(let l=0;l<h+w;l++){
  const a=lines[l].trim().split(/\s+/).map(Number).filter(Boolean), m=l<h?w:h, k=a.length;
  const low=[], high=[], vars=[];
  for(let p=0,j=0;j<k;j++){low[j]=p;p+=a[j]+1;}
  for(let p=m,j=k-1;j>=0;j--){p-=a[j];high[j]=p;p--;}
  for(let j=0;j<k;j++){vars[j]=count+1;count+=high[j]-low[j];}
  const b=(j,p)=>p<low[j]?F:p>=high[j]?T:(vars[j]+p-low[j])*2;
  for(let j=0;j<k;j++){
   for(let p=low[j];p+1<high[j];p++)add(negate(b(j,p)),b(j,p+1));
   if(j)for(let p=low[j];p<=high[j];p++)add(negate(b(j,p)),b(j-1,p-a[j-1]-1));
  }
  for(let p=0;p<m;p++){
   const cell=2*(1+(l<h?l*w+p:p*w+l-h));
   if(!k){add(negate(cell));continue;}
   add(b(0,p),negate(cell)); add(negate(b(k-1,p-a[k-1])),negate(cell));
   for(let j=0;j<k;j++){
    add(negate(b(j,p)), b(j,p-a[j]),cell);
    if(j+1<k)add(negate(b(j,p-a[j])),b(j+1,p),negate(cell));
   }
  }
 }
 return {count,clauses,w,h};
}
export function orderSolve(text, budget=45000000, mode=0){
 const {count:N,clauses,w,h}=encode(text);
 const root=rootUnits(text,mode!==5);
 for(const x of root)clauses.push([Math.abs(x)*2+ +(x<0)]);

 const sz=2*N+2, binary=new Array(sz), watch=new Array(sz),ix=new Int32Array(sz+1);
 const heap=new Int32Array(N+1), index=new Int32Array(N+1), values=new Int8Array(N+1), saved=new Int8Array(N+1);
 const act=new Float64Array(N+1), levels=new Int32Array(N+1), seen=new Uint8Array(N+1), why=[];
 const trail=new Int32Array(N+1), cuts=new Int32Array(N+1), units=[], recent=[];
 let n=0,head=0,dep=0,work=0,conflicts=0,ity=0,inc=1,cnt=0;
 const vtest=x=>values[x>>>1];
 const flag=x=>(x&1)+1;
 const compare=(i,j)=>act[i]>act[j]||act[i]===act[j]&&i<j;
 function up(x){const v=heap[x];while(x>1&&compare(v,heap[x>>>1])){heap[x]=heap[x>>>1];index[heap[x]]=x;x>>>=1;}heap[x]=v;index[v]=x;}
 function insert(v){if(!index[v]){heap[++cnt]=v;up(cnt);}}
 function pop(){
  const r=heap[1],v=heap[cnt--];index[r]=0;if(!cnt)return r;
  let x=1;while(2*x<=cnt){let j=2*x;if(j<cnt&&compare(heap[j+1],heap[j]))j++;if(!compare(heap[j],v))break;heap[x]=heap[j];index[heap[x]]=x;x=j;}
  heap[x]=v;index[v]=x;return r;
 }
 function assign(x,r){const i=x>>>1;levels[i]=dep;values[i]=saved[i]=flag(x);why[i]=r;trail[n++]=x;}
 function install(c,learned=false){
  if(c.length===2){
   (binary[c[0]]??=[]).push(c[1]);(binary[c[1]]??=[]).push(c[0]);
  }else if(c.length===1){if(!learned)units.push(c[0]);}
  else {(watch[c[0]]??=[]).push(c);(watch[c[1]]??=[]).push(c);}
 }
 for(const c of clauses){
  if(!c.length)return {grid:null,work,conflicts};
  for(const x of c)act[x>>>1]+=.0001;
  install(c);
 }
 for(let i=0;i<sz;i++)ix[i+1]=ix[i]+(binary[i]?.length??0);
 const flat=new Int32Array(ix[sz]);
 for(let i=0;i<sz;i++)if(binary[i])flat.set(binary[i],ix[i]);
 binary.fill(undefined);
 for(let v=1;v<=N;v++){
  if(mode===3&&v<=w*h)act[v]+=.1;
  if(mode===4&&v>w*h)act[v]+=.1;
  insert(v);
 }
 for(const x of units){const a=vtest(x);if(!a)assign(x,null);else if(a!==flag(x))return {grid:null,work,conflicts};}
 function prop(){
  while(head<n){
   const bad=trail[head++]^1, bin=binary[bad], ws=watch[bad];
   work+=1+(bin?.length??0)+(ws?.length??0)+ix[bad+1]-ix[bad];
   for(let j=ix[bad],z=ix[bad+1];j<z;j++){
    const y=flat[j],v=vtest(y);
    if(!v)assign(y,bad);else if(v!==flag(y))return [bad,y];
   }
   if(bin)for(let j=0;j<bin.length;j++){
    const y=bin[j],v=vtest(y);
    if(!v)assign(y,bad);
    else if(v!==flag(y))return [bad,y];
   }
   if(ws)for(let j=ws.length-1;j>=0;j--){
    const c=ws[j];if(c[0]===bad)c[0]=c[1],c[1]=bad;
    const x=c[0],v=vtest(x), f=flag(x);if(v===f)continue;
    let k=2;while(k<c.length){const z=c[k],t=vtest(z);if(!t||t===flag(z))break;k++;}
    if(k<c.length){const z=c[k];c[1]=z;c[k]=bad;ws[j]=ws[ws.length-1];ws.pop();(watch[z]??=[]).push(c);}
    else if(v)return c;
    else assign(x,c);
   }
  }
  return null;
 }
 function back(d){
  if(d>=dep)return;
  const b=cuts[d+1];for(let j=n;j>b;){const v=trail[--j]>>>1;values[v]=0;insert(v);}
  dep=d;head=n=b;
 }
 function analyze(c){
  const out=[0], touched=[];let p=0,j=n-1,k=0;
  do{
   if(typeof c==='number')c=[c];
   for(const x of c){
    const v=x>>>1;
    if(v===(p>>>1)||!levels[v]||seen[v])continue;
    seen[v]=1;touched.push(v);act[v]+=inc;if(index[v])up(index[v]);
    if(levels[v]===dep)k++;else out.push(x);
   }
   while(j>=0&&!seen[trail[j]>>>1])j--;
   if(j<0||!k)throw new Error('unexpected conflict');
   p=trail[j--];k--;c=why[p>>>1];
  }while(k);
  out[0]=p^1;
  let m=1;
  for(let i=1;i<out.length;){
   const reason=why[out[i]>>>1], v=out[i]>>>1;
   const have=x=>(x>>>1)===v||!levels[x>>>1]||seen[x>>>1]&&levels[x>>>1]<dep;
   if(reason!=null&&(typeof reason==='number'?have(reason):reason.every(have))){out[i]=out[out.length-1];out.pop();continue;}
   if(i>1&&levels[out[i]>>>1]>levels[out[m]>>>1])m=i;
   i++;
  }
  // A removed slot may have contained the former maximum.
  m=1;for(let i=2;i<out.length;i++)if(levels[out[i]>>>1]>levels[out[m]>>>1])m=i;
  if(m!==1)[out[1],out[m]]=[out[m],out[1]];
  for(const v of touched)seen[v]=0;
  return out;
 }
 let error=prop(),interval=55,next=55,stage=0,decisions=0;
 while(work<budget){
  if(error){
   if(!dep)break;
   const c=analyze(error);conflicts++;
   const d=c.length>1?levels[c[1]>>>1]:0;
   const lbd=c.length<=3?c.length:new Set(c.map(x=>levels[x>>>1])).size;
   // Units just asserted above level zero are never discarded.
   back(d);install(c,true);assign(c[0],c.length===2?c[1]:c.length>2?c:null);
   if(c.length>3&&lbd>3){c.lbd=lbd;recent.push(c);}
   if(conflicts%1800===0&&recent.length>1000){
    const batch=recent.splice(0,Math.floor(recent.length*.55)).sort((a,b)=>b.lbd-a.lbd||b.length-a.length);
    const del=new Set(batch.slice(0,Math.ceil(batch.length*.80)));
    for(const ws of watch)if(ws){let j=0;for(const c of ws)if(!del.has(c))ws[j++]=c;ws.length=j;}
   }
   inc*=mode===1?1.065:1.040;
   if(inc>1e80){inc*=1e-75;for(let i=1;i<=N;i++)act[i]*=1e-75;}
   error=prop();continue;
  }
  if(n===N){
   let grid='';for(let i=1;i<=w*h;i++){grid+=values[i]===1?'#':'.';if(i%w===0)grid+='\n';}
   return {grid,work,conflicts,decisions};
  }
  if(conflicts>=next){back(0);stage++;interval=30+Math.floor(19*Math.sqrt(stage))+(stage%8===7?95:0);next+=interval;}
  let v;do{v=pop();}while(values[v]);
  dep++;cuts[dep]=n;decisions++;
  const bit=saved[v]?saved[v]-1:mode===2||mode===4?+(v<=w*h):+(v>w*h);
  assign(2*v+bit,null);error=prop();
 }
 return {grid:null,work,conflicts,decisions};
}
