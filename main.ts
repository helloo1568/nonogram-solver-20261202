import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {learn} from './cdcl.ts';
import {orderSolve} from './order.ts';
function orient(text,w,h,code){
 if(!code)return [text,x=>x];
 const rows=text.trim().split(/\r?\n/).slice(1), a=rows.slice(0,h),b=rows.slice(h);
 if(code&2){a.reverse(); for(let i=0;i<w;i++)b[i]=b[i].trim().split(/\s+/).reverse().join(' ');}
 if(code&4){b.reverse(); for(let i=0;i<h;i++)a[i]=a[i].trim().split(/\s+/).reverse().join(' ');}
 const bits=code&1?[h,w,...b,...a]:[w,h,...a,...b];
 return [bits[0]+' '+bits[1]+'\n'+bits.slice(2).join('\n')+'\n',grid=>{
  const lines=grid.trim().split('\n');let result='';
  for(let r=0;r<h;r++){for(let c=0;c<w;c++){
   const rr=code&2?h-r-1:r,cc=code&4?w-c-1:c;
   result+=code&1?lines[cc][rr]:lines[rr][cc];
  }result+='\n';}return result;
 }];
}
export function run(input='/input',output='/output'){
 const tests=readdirSync(input).sort().map(id=>{
  const text=readFileSync(join(input,id,'puzzle.txt'),'utf8'),[w,h]=text.trimStart().split(/\s+/,2).map(Number);
  return {id,text,w,h,m:Math.max(w,h),grid:null};
 });
 let budget=485000000;
 function sat(t,cap,code,style){
  if(t.grid||budget<3000000)return;
  const [txt,rev]=orient(t.text,t.w,t.h,code);
  const r=orderSolve(txt,Math.min(cap,budget),style);budget-=Math.max(r.work,500000);
  if(r.grid)t.grid=rev(r.grid);
 }
 for(const t of tests)if(t.m<=32)t.grid=learn(t.text,70000,4).grid;
 for(const t of tests)sat(t,t.m>51?80000000:24000000,0,1);
 for(const t of tests)sat(t,t.m>51?30000000:17000000,3,1);
 for(const t of tests)sat(t,36000000,5,1);
 for(const t of tests)sat(t,55000000,0,2);
 for(const t of tests)sat(t,55000000,1,0);
 for(const t of tests)sat(t,50000000,6,4);
 for(const t of tests){
  const d=join(output,t.id);mkdirSync(d,{recursive:true});
  writeFileSync(join(d,'solution.txt'),t.grid||('.'.repeat(t.w)+'\n').repeat(t.h));
 }
}
if(import.meta.main)run(process.env.MAKEFUN_INPUT_DIR??'/input',process.env.MAKEFUN_OUTPUT_DIR??'/output');
