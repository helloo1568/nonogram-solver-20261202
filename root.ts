// A line's automaton has one state per position in its minimum-length pattern.
// A filled cell advances within a run; an empty cell advances over a required
// separator or loops where extra padding is allowed. These masks span 96 states.
export function root(text,probe){
 const [head,...s]=text.trim().split(/\r?\n/),[w,h]=head.split(/\s+/).map(Number), N=w*h,M=w+h;
 const ids=Array.from({length:M},(_,i)=>Int32Array.from({length:i<h?w:h},(_,j)=>i<h?i*w+j+1:j*w+i-h+1));
 const masks=s.map(s=>{
  let i=0;const m=new Int32Array(10), blocks=s.trim().split(/\s+/).map(Number).filter(Boolean);
  const flag=(o,j)=>m[o+(j>>>5)]|=1<<(j&31);
  flag(6,0);
  for(let j=0;j<blocks.length;j++){
   let b=blocks[j];while(b--)flag(0,i++);
   if(j+1<blocks.length){flag(3,i++);flag(6,i);}
  }
  flag(6,i);m[9]=i;return m;
 });
 const row=Int16Array.from({length:N+1},(_,i)=>Math.floor((i-1)/w)),col=Int16Array.from({length:N+1},(_,i)=>h+(i-1)%w);
 const cells=new Int8Array(Math.max(w,h)), ff=new Int32Array((cells.length+1)*3);
 const board=new Int8Array(N+1), trail=[], imp=new Array(2*N+2);
 const queue=new Int16Array(M+1),waiting=new Uint8Array(M);
 let headq=0,tailq=0,next=0,work=0;
 const ix=x=>x>0?2*x:-2*x+1;
 function push(l){if(!waiting[l]){waiting[l]=1;queue[tailq]=l;tailq=(tailq+1)%queue.length;}}
 function add(x){const u=Math.abs(x);board[u]=Math.sign(x);trail.push(x);push(row[u]);push(col[u]);}
 function pop(m){
  while(trail.length>m)board[Math.abs(trail.pop())]=0;
  next=Math.min(next,m);waiting.fill(0);headq=tailq=0;
 }
 function line(l){
  work++;
  const line=ids[l],n=line.length,[p0,p1,p2,g0,g1,g2,t0,t1,t2,end]=masks[l];
  let a=1,b=0,c=0;
  for(let i=0;i<n;i++){
   const u=i*3,x=board[line[i]];
   ff[u]=a;ff[u+1]=b;ff[u+2]=c;cells[i]=x;
   const s=(x>=0?a&p0:0)|(x<=0?a&g0:0),t=(x>=0?b&p1:0)|(x<=0?b&g1:0),v=(x>=0?c&p2:0)|(x<=0?c&g2:0);
   a=s<<1|(x<=0?a&t0:0);b=t<<1|s>>>31|(x<=0?b&t1:0);c=v<<1|t>>>31|(x<=0?c&t2:0);
  }
  const e=1<<(end&31),j=end>>>5;
  if(!((j===0?a:j===1?b:c)&e))return false;
  a=j===0?e:0;b=j===1?e:0;c=j===2?e:0;
  for(let i=n-1;i>=0;i--){
   const s=a>>>1|b<<31,t=b>>>1|c<<31,v=c>>>1,x=cells[i],u=i*3;
   const e0=x<=0?(s&g0)|(a&t0):0,e1=x<=0?(t&g1)|(b&t1):0,e2=x<=0?(v&g2)|(c&t2):0;
   const f0=x>=0?s&p0:0,f1=x>=0?t&p1:0,f2=x>=0?v&p2:0;
   if(!x){
    const ef=(ff[u]&e0)|(ff[u+1]&e1)|(ff[u+2]&e2), fp=(ff[u]&f0)|(ff[u+1]&f1)|(ff[u+2]&f2);
    if(!ef||!fp)add(fp?line[i]:-line[i]);
   }
   a=e0|f0;b=e1|f1;c=e2|f2;
  }
  return true;
 }
 function prop(){
  while(next<trail.length||headq!==tailq){
   if(next<trail.length){
    const list=imp[ix(trail[next++])];
    if(list)for(let j=list.length-1;j>=0;j--){
     const x=list[j],v=board[Math.abs(x)];if(!v)add(x);else if(v!==Math.sign(x))return false;
    }
   }else{
    const l=queue[headq];headq=(headq+1)%queue.length;waiting[l]=0;if(!line(l))return false;
   }
  }
  return true;
 }
 for(let l=0;l<M;l++)push(l);
 if(!prop()||!probe)return trail;
 const pos=new Int8Array(N+1), w0=work;
 for(let j=0;j<N&&work-w0<250000;j++){
  const i=1+j*7919%N;if(board[i])continue;
  const m=trail.length;pos.fill(0);let forced=0,same=[];
  for(const s of [1,-1]){
   add(s*i);if(!prop()){forced=-s*i;pop(m);break;}
   for(let j=m+1;j<trail.length;j++){
    const t=trail[j],v=Math.abs(t);
    if(s===1)pos[v]=Math.sign(t);else if(pos[v]===Math.sign(t))same.push(t);
    if(j<m+30&&v>i){const a=ix(s*i),b=ix(-t);(imp[a]??=[]).push(t);(imp[b]??=[]).push(-s*i);}
   }
   pop(m);
  }
  if(forced)add(forced);else for(const x of same)if(!board[Math.abs(x)])add(x);
  if(!prop())break;
 }
 return trail;
}
