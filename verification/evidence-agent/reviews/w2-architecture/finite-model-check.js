function independentModelTests(){
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const range=(n)=>Array.from({length:n},(_,i)=>i);
 const spans=(s,n,p)=>s<=p&&p<s+n;
 const live=a=>a.status===1&&a.rev===1&&a.fac===1&&!(a.revoke!==null&&a.revoke<=10);
 const compress=a=>a.filter((v,i)=>i===0||a[i-1]!==v);
 const uniq=a=>[...new Set(a)].sort((x,y)=>x-y);
 function declared(aa,s,n){
   const pp=range(n).map(i=>s+i), out=[];
   for(const p of pp){
     const possible=new Set(aa.filter(a=>live(a)&&spans(a.s,a.n,p)).map(a=>a.page));
     if(possible.size!==1)return null;
     out.push([...possible][0]);
   }
   const ids=uniq(aa.filter(a=>live(a)&&pp.some(p=>spans(a.s,a.n,p))).map(a=>a.id));
   return [compress(out),ids];
 }
 function algorithm(aa,s,n,mut=""){
   const chosen=aa.filter(a=>(mut==="ignore_status" ? a.rev===1&&a.fac===1&&!(a.revoke!==null&&a.revoke<=10) :
       mut==="late_revocation" ? a.status===1&&a.rev===1&&a.fac===1&&!(a.revoke!==null&&a.revoke<10) : live(a)) &&
       (mut==="closed_overlap" ? Math.max(a.s,s)<=Math.min(a.s+a.n,s+n) : Math.max(a.s,s)<Math.min(a.s+a.n,s+n)));
   if(mut==="empty_rejected"&&n===0)return null;
   const gs=[];
   for(let i=0;i<n;i++){
      const ps=chosen.filter(a=>spans(a.s,a.n,s+i)).map(a=>a.page);
      if(!ps.length||(mut!=="first_wins"&&!ps.every(x=>x===ps[0])))return null;
      gs.push(ps[0]);
   }
   return [mut==="global_compress"?[...new Set(gs)]:compress(gs),mut==="ordinary_sort"?chosen.map(a=>a.id).sort((x,y)=>x-y):uniq(chosen.map(a=>a.id))];
 }
 const a=(id,s,n,page,status=1,rev=1,fac=1,revoke=null)=>({id,s,n,page,status,rev,fac,revoke});
 const pool=[];
 for(let s=0;s<3;s++)for(let n=0;n<3;n++)for(let pg=0;pg<2;pg++)for(let id=0;id<2;id++)pool.push(a(id,s,n,pg));
 pool.push(a(0,0,2,1,0),a(0,0,2,1,1,0),a(0,0,2,1,1,1,0),a(0,0,2,1,1,1,1,9),a(0,0,2,1,1,1,1,10),a(0,0,2,1,1,1,1,11));
 const lists=[[],...pool.map(x=>[x]),...pool.flatMap(x=>pool.map(y=>[x,y])),[a(0,0,1,0),a(1,1,1,1),a(2,2,1,0)]];
 const mutants=["ignore_status","late_revocation","closed_overlap","empty_rejected","first_wins","global_compress","ordinary_sort"];
 let pc=0,pbad=0;const pm=Object.fromEntries(mutants.map(x=>[x,{count:0,first:null}]));
 for(const aa of lists)for(let s=0;s<4;s++)for(let n=0;n<4;n++){
   const exp=declared(aa,s,n);pc++;if(!equal(algorithm(aa,s,n),exp))pbad++;
   for(const m of mutants){const got=algorithm(aa,s,n,m);if(!equal(got,exp)){pm[m].count++;if(!pm[m].first)pm[m].first={aa,s,n,exp,got};}}
 }
 function partition(gs,n){return gs.length>0&&gs.every(g=>g.n>=1&&g.s+g.n<=n)&&range(n).every(p=>gs.filter(g=>spans(g.s,g.n,p)).length===1)&&gs.every((g,i)=>i===0||gs[i-1].s<g.s);}
 function chain(gs,n,mut=""){if(!gs.length)return mut==="allow_empty"&&n===0;let start=0;const list=mut==="sort_segments"?[...gs].sort((a,b)=>a.s-b.s):gs;
    for(const g of list){if((mut!=="skip_adjacency"&&g.s!==start)||(mut!=="allow_zero"&&g.n<1))return false;start=g.s+g.n;}
    return mut==="skip_end"||start===n;}
 const segs=[];for(let s=0;s<4;s++)for(let n=0;n<4;n++)segs.push({s,n});
 const sl=[[],...segs.map(x=>[x]),...segs.flatMap(x=>segs.map(y=>[x,y])),...segs.flatMap(x=>segs.flatMap(y=>segs.map(z=>[x,y,z])))];
 const smut=["allow_empty","sort_segments","skip_adjacency","allow_zero","skip_end"];
 let sc=0,sbad=0;const sm=Object.fromEntries(smut.map(x=>[x,{count:0,first:null}]));
 for(const gs of sl)for(let n=0;n<5;n++){const exp=partition(gs,n);sc++;if(chain(gs,n)!==exp)sbad++;for(const m of smut){const got=chain(gs,n,m);if(got!==exp){sm[m].count++;if(!sm[m].first)sm[m].first={gs,n,exp,got};}}}
 return {scope:"Independent finite JavaScript mirror, not Rocq execution or proof",page:{cases:pc,disagreements:pbad,mutants:pm},segments:{cases:sc,disagreements:sbad,mutants:sm}};
}
const result = independentModelTests();
console.log(JSON.stringify(result,null,2));
if(result.page.disagreements || result.segments.disagreements || [...Object.values(result.page.mutants),...Object.values(result.segments.mutants)].some(m=>!m.count)) process.exitCode=1;
