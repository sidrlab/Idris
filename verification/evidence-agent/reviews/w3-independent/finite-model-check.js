// Review-only independent finite formula models. Run: node finite-model-check.js
function audit(){
  const counts={partition:0,lease:0,policy:0,page:0}, mismatches=[], mutants={};
  function check(k,a,b,x){counts[k]++; if(JSON.stringify(a)!==JSON.stringify(b)&&mismatches.length<10)mismatches.push({k,a,b,x});}
  function hit(k,x){if(!mutants[k])mutants[k]={count:0,witness:x};mutants[k].count++;}
  const ints=[];for(let off=0;off<=4;off++)for(let len=0;len<=4;len++)ints.push({off,len});
  function listTest(gs){for(let n=0;n<=4;n++){
    const bounded=gs.every(g=>g.len>=1&&g.off+g.len<=n);
    const covered=Array.from({length:n},(_,p)=>gs.filter(g=>g.off<=p&&p<g.off+g.len).length===1).every(Boolean);
    const ordered=gs.every((g,i)=>i===0||gs[i-1].off<g.off);
    const prop=bounded&&covered&&ordered&&gs.length>0;
    let cursor=0,ok=gs.length>0;for(const g of gs){if(g.off!==cursor||g.len===0)ok=false;cursor+=g.len;}ok=ok&&cursor===n;
    check("partition",prop,ok,{gs,n});
    if(bounded&&covered&&gs.length>0&&!prop)hit("partition_drop_order",{gs,n});
    if(bounded&&covered&&ordered&&!prop)hit("partition_drop_nonempty",{gs,n});
    if(covered&&ordered&&gs.length>0&&!prop)hit("partition_drop_bounds",{gs,n});
    const weakCoverage=Array.from({length:n},(_,p)=>gs.some(g=>g.off<=p&&p<g.off+g.len)).every(Boolean);
    if(bounded&&weakCoverage&&ordered&&gs.length>0&&!prop)hit("partition_drop_unique",{gs,n});
  }}
  function lists(gs){listTest(gs);if(gs.length<3)for(const g of ints)lists([...gs,g]);}lists([]);
  for(let t=0;t<=5;t++)for(let cap=0;cap<=5;cap++)for(let mask=0;mask<128;mask++){
    const ev=Array.from({length:7},(_,i)=>i).filter(i=>mask>>i&1);
    const minimum=Math.min(cap,...ev.filter(b=>b>t));
    for(let v=0;v<=6;v++){
      const p=v<=cap&&ev.every(b=>b<=t||v<=b)&&(v===cap||(ev.includes(v)&&t<v));
      check("lease",p,v===minimum,{t,cap,ev,v});
      if(v<=cap&&ev.every(b=>b<=t||v<=b)&&!p)hit("lease_drop_witness",{t,cap,ev,v});
      const bad=v<=cap&&ev.every(b=>b<t||v<=b)&&(v===cap||(ev.includes(v)&&t<=v));
      if(bad!==p)hit("lease_closed_lower_boundary",{t,cap,ev,v});
    }
  }
  // Rules: match including exact provider or wildcard, half-open interval, basis revocation.
  const rules=[];
  for(const effect of ["A","D"])for(const pat of ["*","P","Q"])for(const from of [0,1])for(const until of [1,2])for(const revoked of [false,true])if(from<until)rules.push({effect,pat,from,until,revoked});
  const ruleSets=[[]];for(const a of rules){ruleSets.push([a]);for(const b of rules)ruleSets.push([a,b]);}
  for(const rs of ruleSets)for(const prv of [null,"P","Q"])for(let t=0;t<=2;t++)for(const objRevoked of [false,true]){
    const applicable=r=>(r.pat==="*"||r.pat===prv)&&r.from<=t&&t<r.until;
    const permit=!objRevoked&&rs.some(r=>r.effect==="A"&&applicable(r)&&!r.revoked)&&!rs.some(r=>r.effect==="D"&&applicable(r));
    let d="Unknown";const live=rs.filter(applicable);
    if(objRevoked)d="Revoked";else if(live.some(r=>r.effect==="D"))d="RuleDenied";else if(live.some(r=>r.effect==="A"&&!r.revoked))d="Allow";else if(live.some(r=>r.effect==="A"&&r.revoked))d="Revoked";
    check("policy",permit,d==="Allow",{rs,prv,t,objRevoked});
    const bad=!objRevoked&&live.some(r=>r.effect==="A"&&!r.revoked)&&!live.some(r=>r.effect==="D"&&!r.revoked);
    if(bad!==permit)hit("policy_revoked_deny_disappears",{rs,prv,t,objRevoked});
    const bad2=permit&&!live.some(r=>r.effect==="A"&&r.revoked);
    if(bad2!==permit)hit("policy_any_revoked_allow_denies",{rs,prv,t,objRevoked});
    const bad3=!objRevoked&&rs.some(r=>r.effect==="A"&&!r.revoked&&(r.pat==="*"||r.pat===prv)&&r.from<=t&&t<=r.until)&&!rs.some(r=>r.effect==="D"&&(r.pat==="*"||r.pat===prv)&&r.from<=t&&t<=r.until);
    if(bad3!==permit)hit("policy_inclusive_until",{rs,prv,t,objRevoked});
  }
  const anchors=[];for(let start=0;start<=3;start++)for(let len=0;len<=3;len++)for(const page of [1,2])for(const state of ["live","candidate","revoked","other_fac","other_rev"])anchors.push({start,len,page,state});
  function pageSpec(as,s,n,fb){
    const live=as.map((a,id)=>({...a,id})).filter(a=>a.state==="live");
    const points=Array.from({length:n},(_,i)=>s+i);
    const hits=p=>live.filter(a=>a.start<=p&&p<a.start+a.len);
    const pages=points.map(p=>[...new Set(hits(p).map(a=>a.page))]);
    const C=pages.every(g=>g.length===1);
    const ids=live.filter(a=>points.some(p=>a.start<=p&&p<a.start+a.len)).map(a=>a.id);
    let ps=[];if(C)for(const [p] of pages){if(ps.at(-1)!==p)ps.push(p);}
    return {status:C?"Verified":fb?"TextOnly":"Withheld",ps,ids};
  }
  function pageOracle(as,s,n,fb){
    const table=new Map(),used=new Set();
    as.forEach((a,id)=>{if(a.state!=="live")return;for(let p=a.start;p<a.start+a.len;p++){if(p<s||p>=s+n)continue;if(!table.has(p))table.set(p,new Set());table.get(p).add(a.page);used.add(id);}});
    let good=true,ps=[];for(let p=s;p<s+n;p++){const at=table.get(p);if(!at||at.size!==1){good=false;continue;}const pg=[...at][0];if(ps.at(-1)!==pg)ps.push(pg);}
    return {status:good?"Verified":fb?"TextOnly":"Withheld",ps:good?ps:[],ids:[...used].sort((a,b)=>a-b)};
  }
  for(let i=0;i<anchors.length;i++)for(let j=0;j<anchors.length;j++)for(let s=0;s<=3;s++)for(let n=0;n<=3;n++)for(const fb of [false,true]){
    const as=[anchors[i],anchors[j]],a=pageSpec(as,s,n,fb),b=pageOracle(as,s,n,fb);
    check("page",a,b,{as,s,n,fb});if(a.status==="TextOnly"&&a.ids.length)hit("page_fallback_discards_lease_anchors",{as,s,n,fb,a});
  }
  const duplicate={basis:[{pid:1,rev:3,aoff:3,len:4,vu:11},{pid:1,rev:3,aoff:3,len:4,vu:12}],record:{rev:3,aoff:3,len:4},leases:[19,14]};
  duplicate.out=duplicate.basis.map(q=>({rev:q.rev,aoff:q.aoff,len:q.len,vu:Math.min(...duplicate.leases,q.vu)}));
  return {counts,total:Object.values(counts).reduce((a,b)=>a+b,0),mismatches,mutants,duplicate,scope:"finite independent formula models, not execution of Gallina or proof of universal equivalence"};
}
const result = audit(); console.log(JSON.stringify(result,null,2)); if (result.mismatches.length) process.exitCode=1;
