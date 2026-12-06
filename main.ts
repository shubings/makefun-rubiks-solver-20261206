import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
// Rubik's cube solver: Kociemba two-phase search with multi-axis views, stronger phase-2 pruning
// (full corner / UD-edge permutation x slice tables), a flip+twist phase-1 table, heuristic move
// ordering and phase-1 leaves ordered by phase-2 lower bound. Cubie model and two-phase coordinates
// derived from cubejs 1.3.2 (MIT, Copyright (c) 2013-2017 Petri Lehtinen, Copyright (c) 2018
// Ludovic Fernandez) as ported in the competition kit's baseline; search driver, tables and views
// are this entry's own. Deterministic: budgets count search nodes, never the clock.

const FACES = 'URFDLB';
const [URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB]=[0,1,2,3,4,5,6,7];
const [UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR]=[0,1,2,3,4,5,6,7,8,9,10,11];
const f=(face,n)=>9*FACES.indexOf(face)+n-1;
const CORNER_FACELET=[[f('U',9),f('R',1),f('F',3)],[f('U',7),f('F',1),f('L',3)],[f('U',1),f('L',1),f('B',3)],[f('U',3),f('B',1),f('R',3)],[f('D',3),f('F',9),f('R',7)],[f('D',1),f('L',9),f('F',7)],[f('D',7),f('B',9),f('L',7)],[f('D',9),f('R',9),f('B',7)]];
const EDGE_FACELET=[[f('U',6),f('R',2)],[f('U',8),f('F',2)],[f('U',4),f('L',2)],[f('U',2),f('B',2)],[f('D',6),f('R',8)],[f('D',2),f('F',8)],[f('D',4),f('L',8)],[f('D',8),f('B',8)],[f('F',6),f('R',4)],[f('F',4),f('L',6)],[f('B',6),f('L',4)],[f('B',4),f('R',6)]];
const CORNER_COLOR=['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EDGE_COLOR=['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];
const BASIC=Object.freeze([
 {cp:[UBR,URF,UFL,ULB,DFR,DLF,DBL,DRB],co:[0,0,0,0,0,0,0,0],ep:[UB,UR,UF,UL,DR,DF,DL,DB,FR,FL,BL,BR],eo:[0,0,0,0,0,0,0,0,0,0,0,0]},
 {cp:[DFR,UFL,ULB,URF,DRB,DLF,DBL,UBR],co:[2,0,0,1,1,0,0,2],ep:[FR,UF,UL,UB,BR,DF,DL,DB,DR,FL,BL,UR],eo:[0,0,0,0,0,0,0,0,0,0,0,0]},
 {cp:[UFL,DLF,ULB,UBR,URF,DFR,DBL,DRB],co:[1,2,0,0,2,1,0,0],ep:[UR,FL,UL,UB,DR,FR,DL,DB,UF,DF,BL,BR],eo:[0,1,0,0,0,1,0,0,1,1,0,0]},
 {cp:[URF,UFL,ULB,UBR,DLF,DBL,DRB,DFR],co:[0,0,0,0,0,0,0,0],ep:[UR,UF,UL,UB,DF,DL,DB,DR,FR,FL,BL,BR],eo:[0,0,0,0,0,0,0,0,0,0,0,0]},
 {cp:[URF,ULB,DBL,UBR,DFR,UFL,DLF,DRB],co:[0,1,2,0,0,2,1,0],ep:[UR,UF,BL,UB,DR,DF,FL,DB,FR,UL,DL,BR],eo:[0,0,0,0,0,0,0,0,0,0,0,0]},
 {cp:[URF,UFL,UBR,DRB,DFR,DLF,ULB,DBL],co:[0,0,1,2,0,0,2,1],ep:[UR,UF,UL,BR,DR,DF,DL,BL,FR,FL,UB,DB],eo:[0,0,0,1,0,0,0,1,0,0,1,1]},
]);
class Cube{
 constructor(o){ this.cp=o?o.cp.slice():[0,1,2,3,4,5,6,7]; this.co=o?o.co.slice():[0,0,0,0,0,0,0,0]; this.ep=o?o.ep.slice():[0,1,2,3,4,5,6,7,8,9,10,11]; this.eo=o?o.eo.slice():[0,0,0,0,0,0,0,0,0,0,0,0]; }
 clone(){ return new Cube(this); }
 cornerMultiply(m){ const cp=new Array(8),co=new Array(8); for(let to=0;to<8;to++){ const from=m.cp[to]; cp[to]=this.cp[from]; co[to]=(this.co[from]+m.co[to])%3; } this.cp=cp; this.co=co; return this; }
 edgeMultiply(m){ const ep=new Array(12),eo=new Array(12); for(let to=0;to<12;to++){ const from=m.ep[to]; ep[to]=this.ep[from]; eo[to]=(this.eo[from]+m.eo[to])%2; } this.ep=ep; this.eo=eo; return this; }
 turn(m){ const face=BASIC[(m/3)|0]; for(let k=0;k<=m%3;k++) this.cornerMultiply(face).edgeMultiply(face); return this; }
 apply(moves){ for(const m of moves) this.turn(m); return this; }
 isSolved(){ for(let i=0;i<8;i++) if(this.cp[i]!==i||this.co[i]!==0) return false; for(let i=0;i<12;i++) if(this.ep[i]!==i||this.eo[i]!==0) return false; return true; }
 toFacelets(){ const out=new Array(54); for(let i=0;i<6;i++) out[9*i+4]=FACES[i]; for(let i=0;i<8;i++) for(let n=0;n<3;n++) out[CORNER_FACELET[i][(n+this.co[i])%3]]=CORNER_COLOR[this.cp[i]][n]; for(let i=0;i<12;i++) for(let n=0;n<2;n++) out[EDGE_FACELET[i][(n+this.eo[i])%2]]=EDGE_COLOR[this.ep[i]][n]; return out.join(''); }
 static fromFacelets(s){ if(typeof s!=='string'||!/^[URFDLB]{54}$/.test(s)) return null; for(let i=0;i<6;i++) if(s[9*i+4]!==FACES[i]) return null; const c=new Cube(); const seenC=new Set();
  for(let i=0;i<8;i++){ let ori=0; while(ori<3&&s[CORNER_FACELET[i][ori]]!=='U'&&s[CORNER_FACELET[i][ori]]!=='D') ori++; if(ori===3) return null; const col1=s[CORNER_FACELET[i][(ori+1)%3]],col2=s[CORNER_FACELET[i][(ori+2)%3]]; const j=CORNER_COLOR.findIndex(cc=>cc[0]===s[CORNER_FACELET[i][ori]]&&cc[1]===col1&&cc[2]===col2); if(j<0||seenC.has(j)) return null; seenC.add(j); c.cp[i]=j; c.co[i]=ori; }
  const seenE=new Set(); for(let i=0;i<12;i++){ const a=s[EDGE_FACELET[i][0]],b=s[EDGE_FACELET[i][1]]; let j=EDGE_COLOR.findIndex(ec=>ec[0]===a&&ec[1]===b); let o=0; if(j<0){ j=EDGE_COLOR.findIndex(ec=>ec[0]===b&&ec[1]===a); o=1; } if(j<0||seenE.has(j)) return null; seenE.add(j); c.ep[i]=j; c.eo[i]=o; }
  if(c.toFacelets()!==s) return null; return c; }
}
const moveName=m=>FACES[(m/3)|0]+['','2',"'"][m%3];

// move source permutations: applying move m maps new_p[to]=old_p[SRC[to]]
const SRC_C=[],SRC_E=[];
{ const c=new Cube(); for(let m=0;m<18;m++){ c.cp=[0,1,2,3,4,5,6,7]; c.co=[0,0,0,0,0,0,0,0]; c.ep=[0,1,2,3,4,5,6,7,8,9,10,11]; c.eo=[0,0,0,0,0,0,0,0,0,0,0,0]; c.turn(m); SRC_C.push(Int8Array.from(c.cp)); SRC_E.push(Int8Array.from(c.ep)); } }

// ---- coordinates (cubejs) ----
const Cnk=(n,k)=>{ if(n<k) return 0; if(k>n/2) k=n-k; let s=1; for(let i=n,j=1;i!==n-k;i--,j++){ s*=i; s/=j; } return s; };
const factorial=n=>{ let r=1; for(let i=2;i<=n;i++) r*=i; return r; };
const rotateLeft=(a,l,r)=>{ const t=a[l]; for(let i=l;i<r;i++) a[i]=a[i+1]; a[r]=t; };
const rotateRight=(a,l,r)=>{ const t=a[r]; for(let i=r;i>l;i--) a[i]=a[i-1]; a[l]=t; };
function permutationIndex(corners,start,end,fromEnd=false){
 const maxOur=end-start, maxB=factorial(maxOur+1), maxAll=corners?7:11, name=corners?'cp':'ep';
 const our=new Array(maxOur+1).fill(0);
 return {
  set(cube,index){ for(let i=0;i<=maxOur;i++) our[i]=i+start; let b=index%maxB, a=(index/maxB)|0; const perm=cube[name]; for(let i=0;i<=maxAll;i++) perm[i]=-1;
   for(let j=1;j<=maxOur;j++){ let k=b%(j+1); b=(b/(j+1))|0; while(k>0){ rotateRight(our,0,j); k--; } }
   let x=maxOur;
   if(fromEnd){ for(let j=0;j<=maxAll;j++){ const c=Cnk(maxAll-j,x+1); if(a-c>=0){ perm[j]=our[maxOur-x]; a-=c; x--; } } }
   else { for(let j=maxAll;j>=0;j--){ const c=Cnk(j,x+1); if(a-c>=0){ perm[j]=our[x]; a-=c; x--; } } }
   return cube; },
  get(cube){ const perm=cube[name]; for(let i=0;i<=maxOur;i++) our[i]=-1; let a=0,b=0,x=0;
   if(fromEnd){ for(let j=maxAll;j>=0;j--){ if(start<=perm[j]&&perm[j]<=end){ a+=Cnk(maxAll-j,x+1); our[maxOur-x]=perm[j]; x++; } } }
   else { for(let j=0;j<=maxAll;j++){ if(start<=perm[j]&&perm[j]<=end){ a+=Cnk(j,x+1); our[x]=perm[j]; x++; } } }
   for(let j=maxOur;j>=0;j--){ let k=0; while(our[j]!==start+j){ rotateLeft(our,0,j); k++; } b=(j+1)*b+k; }
   return a*maxB+b; },
 };
}
const FACT=[1,1,2,6,24,120,720,5040,40320];
function rank8(p){ let r=0; for(let i=0;i<8;i++){ let c=0; for(let j=i+1;j<8;j++) if(p[j]<p[i]) c++; r+=c*FACT[7-i]; } return r; }
function unrank8(r,out){ const avail=[0,1,2,3,4,5,6,7]; for(let i=0;i<8;i++){ const idx=(r/FACT[7-i])|0; r%=FACT[7-i]; out[i]=avail[idx]; avail.splice(idx,1); } return out; }
const COORD={
 twist:{ set(cube,twist){ let parity=0; for(let i=6;i>=0;i--){ const ori=twist%3; twist=(twist/3)|0; cube.co[i]=ori; parity+=ori; } cube.co[7]=(3-(parity%3))%3; return cube; }, get(cube){ let v=0; for(let i=0;i<=6;i++) v=3*v+cube.co[i]; return v; } },
 flip:{ set(cube,flip){ let parity=0; for(let i=10;i>=0;i--){ const ori=flip%2; flip=(flip/2)|0; cube.eo[i]=ori; parity+=ori; } cube.eo[11]=(2-(parity%2))%2; return cube; }, get(cube){ let v=0; for(let i=0;i<=10;i++) v=2*v+cube.eo[i]; return v; } },
 URFtoDLF:permutationIndex(true,0,5), URtoUL:permutationIndex(false,0,2), UBtoDF:permutationIndex(false,3,5), URtoDF:permutationIndex(false,0,5), FRtoBR:permutationIndex(false,8,11,true),
};
const cornerParity=cube=>{ let s=0; for(let i=7;i>=1;i--) for(let j=i-1;j>=0;j--) if(cube.cp[j]>cube.cp[i]) s++; return s%2; };
const N_TWIST=2187,N_FLIP=2048,N_FRtoBR=11880,N_SLICE1=495,N_SLICE2=24,N_URFtoDLF=20160,N_URtoDF=20160,N_URtoUL=1320,N_UBtoDF=1320,N_PERM8=40320;
const PARITY_MOVE=[[1,0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,1],[0,1,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,0]];
const MOVES2=[0,1,2,4,7,9,10,11,13,16];
const IN_MOVES2=new Uint8Array(18); for(const m of MOVES2) IN_MOVES2[m]=1;
const NEXT1=Array.from({length:7},(_,last)=>{ const out=[]; for(let face=0;face<6;face++) if(last===6||(face!==last&&face!==last-3)) for(let p=0;p<3;p++) out.push(face*3+p); return Int8Array.from(out); });
const NEXT2=Array.from({length:7},(_,last)=>Int8Array.from(MOVES2.filter(m=>last===6||(((m/3)|0)!==last&&((m/3)|0)!==last-3))));
const T={};
const _tcp=new Array(8),_tco=new Array(8),_tep=new Array(12),_teo=new Array(12);
function moveTable(corners,coord,size){ const table=new Int32Array(size*18); const cube=new Cube();
 for(let i=0;i<size;i++){ COORD[coord].set(cube,i);
  for(let j=0;j<6;j++){ const B=BASIC[j];
   for(let k=0;k<3;k++){
    if(corners){ for(let to=0;to<8;to++){ const from=B.cp[to]; _tcp[to]=cube.cp[from]; _tco[to]=(cube.co[from]+B.co[to])%3; } for(let to=0;to<8;to++){ cube.cp[to]=_tcp[to]; cube.co[to]=_tco[to]; } }
    else { for(let to=0;to<12;to++){ const from=B.ep[to]; _tep[to]=cube.ep[from]; _teo[to]=(cube.eo[from]+B.eo[to])%2; } for(let to=0;to<12;to++){ cube.ep[to]=_tep[to]; cube.eo[to]=_teo[to]; } }
    table[i*18+j*3+k]=COORD[coord].get(cube);
   }
   if(corners){ for(let to=0;to<8;to++){ const from=B.cp[to]; _tcp[to]=cube.cp[from]; _tco[to]=(cube.co[from]+B.co[to])%3; } for(let to=0;to<8;to++){ cube.cp[to]=_tcp[to]; cube.co[to]=_tco[to]; } }
   else { for(let to=0;to<12;to++){ const from=B.ep[to]; _tep[to]=cube.ep[from]; _teo[to]=(cube.eo[from]+B.eo[to])%2; } for(let to=0;to<12;to++){ cube.ep[to]=_tep[to]; cube.eo[to]=_teo[to]; } }
  } } return table; }
function perm8MoveTable(srcs){ const table=new Int32Array(N_PERM8*18); const p=new Array(8), q=new Array(8);
 for(let i=0;i<N_PERM8;i++){ unrank8(i,p); for(let m=0;m<18;m++){ const s=srcs[m]; for(let t=0;t<8;t++) q[t]=p[s[t]]; table[i*18+m]=rank8(q); } } return table; }
function initTables(){
 if(T.ready) return;
 T.twist=moveTable(true,'twist',N_TWIST); T.flip=moveTable(false,'flip',N_FLIP); T.FRtoBR=moveTable(false,'FRtoBR',N_FRtoBR);
 T.URFtoDLF=moveTable(true,'URFtoDLF',N_URFtoDLF); T.URtoDF=moveTable(false,'URtoDF',N_URtoDF); T.URtoUL=moveTable(false,'URtoUL',N_URtoUL); T.UBtoDF=moveTable(false,'UBtoDF',N_UBtoDF);
 T.cornerPerm=perm8MoveTable(SRC_C); T.edgeUDPerm=perm8MoveTable(SRC_E.map(s=>s.slice(0,8)));
 T.merge=new Int32Array(336*336); const a=new Cube(),b=new Cube();
 for(let x=0;x<336;x++) for(let y=0;y<336;y++){ COORD.URtoUL.set(a,x); COORD.UBtoDF.set(b,y); let v=0; for(let i=0;i<8;i++){ if(a.ep[i]!==-1){ if(b.ep[i]!==-1){ v=-1; break; } b.ep[i]=a.ep[i]; } } T.merge[x*336+y]=v===-1?-1:COORD.URtoDF.get(b); }
 // BFS pruning tables (inline)
 { const size=N_SLICE1*N_FLIP, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, slice=i%N_SLICE1, flip=(i/N_SLICE1)|0, fb=flip*18, sb=slice*24*18;
    for(let m=0;m<18;m++){ const j=T.flip[fb+m]*N_SLICE1+((T.FRtoBR[sb+m]/24)|0); if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.sliceFlip=tab; }
 { const size=N_SLICE1*N_TWIST, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, slice=i%N_SLICE1, twist=(i/N_SLICE1)|0, tb=twist*18, sb=slice*24*18;
    for(let m=0;m<18;m++){ const j=T.twist[tb+m]*N_SLICE1+((T.FRtoBR[sb+m]/24)|0); if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.sliceTwist=tab; }
 { const size=N_FLIP*N_TWIST, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, twist=i%N_TWIST, flip=(i/N_TWIST)|0, fb=flip*18, tb=twist*18;
    for(let m=0;m<18;m++){ const j=T.flip[fb+m]*N_TWIST+T.twist[tb+m]; if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.flipTwist=tab; }
 { const size=N_URFtoDLF*N_SLICE2*2, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, parity=i%2, slice=((i/2)|0)%N_SLICE2, c=(i/48)|0, cb=c*18, sb=slice*18;
    for(let k=0;k<10;k++){ const m=MOVES2[k]; const j=(T.URFtoDLF[cb+m]*N_SLICE2+T.FRtoBR[sb+m])*2+PARITY_MOVE[parity][m]; if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.sliceURFtoDLFParity=tab; }
 { const size=N_URtoDF*N_SLICE2*2, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, parity=i%2, slice=((i/2)|0)%N_SLICE2, c=(i/48)|0, cb=c*18, sb=slice*18;
    for(let k=0;k<10;k++){ const m=MOVES2[k]; const j=(T.URtoDF[cb+m]*N_SLICE2+T.FRtoBR[sb+m])*2+PARITY_MOVE[parity][m]; if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.sliceURtoDFParity=tab; }
 { const size=N_PERM8*N_SLICE2, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, slice=i%N_SLICE2, cp=(i/N_SLICE2)|0, cb=cp*18, sb=slice*18;
    for(let k=0;k<10;k++){ const m=MOVES2[k]; const j=T.cornerPerm[cb+m]*N_SLICE2+T.FRtoBR[sb+m]; if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.cornerSlice=tab; }
 { const size=N_PERM8*N_SLICE2, tab=new Uint8Array(size).fill(255), q=new Int32Array(size); let h=0,t=0; tab[0]=0; q[t++]=0;
   while(h<t){ const i=q[h++], d=tab[i]+1, slice=i%N_SLICE2, ep=(i/N_SLICE2)|0, eb=ep*18, sb=slice*18;
    for(let k=0;k<10;k++){ const m=MOVES2[k]; const j=T.edgeUDPerm[eb+m]*N_SLICE2+T.FRtoBR[sb+m]; if(tab[j]===255){ tab[j]=d; q[t++]=j; } } } T.edgeSlice=tab; }
 T.ready=true;
}
const dist1=(flip,twist,slice)=>Math.max(T.sliceFlip[flip*N_SLICE1+slice],T.sliceTwist[twist*N_SLICE1+slice],T.flipTwist[flip*N_TWIST+twist]);
const dist2=(urtodf,urftodlf,frtobr,parity,cp8,ep8)=>Math.max(T.sliceURtoDFParity[(urtodf*N_SLICE2+frtobr)*2+parity],T.sliceURFtoDLFParity[(urftodlf*N_SLICE2+frtobr)*2+parity],T.cornerSlice[cp8*N_SLICE2+frtobr],T.edgeSlice[ep8*N_SLICE2+frtobr]);

function solveView(cube,{maxLength=24,nodes=Infinity,first=false,leafCap=Infinity,d1cap=14}={}){
 initTables();
 const tFlip=T.flip,tTwist=T.twist,tFR=T.FRtoBR,tURF=T.URFtoDLF,tURDF=T.URtoDF,tURUL=T.URtoUL,tUBDF=T.UBtoDF,tCP=T.cornerPerm,tEP=T.edgeUDPerm,tMerge=T.merge;
 const pSF=T.sliceFlip,pST=T.sliceTwist,pFT=T.flipTwist,pSUD=T.sliceURtoDFParity,pSURF=T.sliceURFtoDLFParity,pCS=T.cornerSlice,pES=T.edgeSlice;
 const flip0=COORD.flip.get(cube), twist0=COORD.twist.get(cube), frtobr0=COORD.FRtoBR.get(cube), slice0=(frtobr0/24)|0;
 const parity0=cornerParity(cube), urftodlf0=COORD.URFtoDLF.get(cube), urtoul0=COORD.URtoUL.get(cube), ubtodf0=COORD.UBtoDF.get(cube), cp80=rank8(cube.cp);
 const ep0=cube.ep.slice();
 const path=new Int8Array(64);
 let best=null, bestLen=maxLength+1, spent=0, stop=false;
 const leaves=[];
 const candMStack=Array.from({length:64},()=>new Int8Array(18)), candDStack=Array.from({length:64},()=>new Int8Array(18));
 const chUrtodf=Array.from({length:64},()=>new Int32Array(18)), chUrftodlf=Array.from({length:64},()=>new Int32Array(18)), chFrtobr=Array.from({length:64},()=>new Int32Array(18)), chCp8=Array.from({length:64},()=>new Int32Array(18)), chEp8=Array.from({length:64},()=>new Int32Array(18)), chParity=Array.from({length:64},()=>new Int8Array(18));
 let leafSpent0=0, leafStop=false;
 function phase2(depth,togo,urtodf,urftodlf,frtobr,parity,cp8,ep8,last){
  if(++spent>nodes){ stop=true; return false; }
  if(spent-leafSpent0>leafCap){ leafStop=true; return false; }
  let d=pSUD[(urtodf*24+frtobr)*2+parity]; { const x=pSURF[(urftodlf*24+frtobr)*2+parity]; if(x>d)d=x; const y=pCS[cp8*24+frtobr]; if(y>d)d=y; const z=pES[ep8*24+frtobr]; if(z>d)d=z; }
  if(togo===0) return d===0;
  if(d>togo) return false;
  const next=NEXT2[last]; const candM=candMStack[depth], candD=candDStack[depth];
  const cU=chUrtodf[depth], cC=chUrftodlf[depth], cF=chFrtobr[depth], cP=chCp8[depth], cE=chEp8[depth], cPa=chParity[depth];
  let n=0;
  for(let k=0;k<next.length;k++){ const m=next[k];
   const nu=tURDF[urtodf*18+m], nc=tURF[urftodlf*18+m], nf=tFR[frtobr*18+m], npa=PARITY_MOVE[parity][m], ncp=tCP[cp8*18+m], nep=tEP[ep8*18+m];
   let cd=pSUD[(nu*24+nf)*2+npa]; { const x=pSURF[(nc*24+nf)*2+npa]; if(x>cd)cd=x; const y=pCS[ncp*24+nf]; if(y>cd)cd=y; const z=pES[nep*24+nf]; if(z>cd)cd=z; }
   if(cd<=togo-1){ candM[n]=m; candD[n]=cd; cU[n]=nu; cC[n]=nc; cF[n]=nf; cPa[n]=npa; cP[n]=ncp; cE[n]=nep; n++; } }
  for(let i=1;i<n;i++){ const m=candM[i], dd=candD[i], u=cU[i], c=cC[i], f2=cF[i], pa=cPa[i], pp=cP[i], ee=cE[i]; let j=i-1;
   while(j>=0&&(candD[j]>dd||(candD[j]===dd&&candM[j]>m))){ candM[j+1]=candM[j]; candD[j+1]=candD[j]; cU[j+1]=cU[j]; cC[j+1]=cC[j]; cF[j+1]=cF[j]; cPa[j+1]=cPa[j]; cP[j+1]=cP[j]; cE[j+1]=cE[j]; j--; }
   candM[j+1]=m; candD[j+1]=dd; cU[j+1]=u; cC[j+1]=c; cF[j+1]=f2; cPa[j+1]=pa; cP[j+1]=pp; cE[j+1]=ee; }
  for(let k=0;k<n;k++){ const m=candM[k]; path[depth]=m; if(phase2(depth+1,togo-1,cU[k],cC[k],cF[k],cPa[k],cP[k],cE[k],(m/3)|0)) return true; if(stop||leafStop) return false; }
  return false;
 }
 const epTmp=new Int8Array(12), epTmp2=new Int8Array(12);
 function phase1(depth,togo,flip,twist,slice,last){
  if(++spent>nodes){ stop=true; return; }
  let d=pSF[flip*495+slice]; { const x=pST[twist*495+slice]; if(x>d)d=x; const y=pFT[flip*2187+twist]; if(y>d)d=y; }
  if(togo===0){
   if(d===0&&(depth===0||!IN_MOVES2[path[depth-1]])){
    // phase-2 coords at this leaf: apply path to initial coords
    let urftodlf=urftodlf0, frtobr=frtobr0, urtoul=urtoul0, ubtodf=ubtodf0, parity=parity0, cp8=cp80;
    for(let t=0;t<12;t++) epTmp[t]=ep0[t];
    for(let i=0;i<depth;i++){ const m=path[i]; urftodlf=tURF[urftodlf*18+m]; frtobr=tFR[frtobr*18+m]; urtoul=tURUL[urtoul*18+m]; ubtodf=tUBDF[ubtodf*18+m]; parity=PARITY_MOVE[parity][m]; cp8=tCP[cp8*18+m]; const src=SRC_E[m]; for(let t=0;t<12;t++) epTmp2[t]=epTmp[src[t]]; for(let t=0;t<12;t++) epTmp[t]=epTmp2[t]; }
    const urtodf=tMerge[urtoul*336+ubtodf];
    const ep8=rank8(epTmp);
    let d2min=pSUD[(urtodf*24+frtobr)*2+parity]; { const x=pSURF[(urftodlf*24+frtobr)*2+parity]; if(x>d2min)d2min=x; const y=pCS[cp8*24+frtobr]; if(y>d2min)d2min=y; const z=pES[ep8*24+frtobr]; if(z>d2min)d2min=z; }
    if(depth+d2min<bestLen) leaves.push({p:path.slice(0,depth),urtodf,urftodlf,frtobr,parity,cp8,ep8,d2min,last:depth===0?6:(path[depth-1]/3)|0});
   }
   return;
  }
  if(d>togo) return;
  const next=NEXT1[last];
  for(let k=0;k<next.length;k++){ const m=next[k]; path[depth]=m;
   phase1(depth+1,togo-1,tFlip[flip*18+m],tTwist[twist*18+m],(tFR[slice*24*18+m]/24)|0,(m/3)|0);
   if(stop) return;
  }
 }
 let d1min=pSF[flip0*495+slice0]; { const x=pST[twist0*495+slice0]; if(x>d1min)d1min=x; const y=pFT[flip0*2187+twist0]; if(y>d1min)d1min=y; }
 for(let d1=d1min; d1<bestLen&&d1<=d1cap&&!stop; d1++){
  leaves.length=0;
  phase1(0,d1,flip0,twist0,slice0,6);
  leaves.sort((a,b)=>a.d2min-b.d2min);
  for(const leaf of leaves){
   if(stop) break;
   if(d1+leaf.d2min>=bestLen) break;
   for(let i=0;i<d1;i++) path[i]=leaf.p[i];
   leafSpent0=spent; leafStop=false;
   for(let d2=leaf.d2min; d1+d2<bestLen; d2++){
    if(phase2(d1,d2,leaf.urtodf,leaf.urftodlf,leaf.frtobr,leaf.parity,leaf.cp8,leaf.ep8,leaf.last)){ best=Array.from(path.subarray(0,d1+d2)); bestLen=d1+d2; if(first) stop=true; break; }
    if(stop||leafStop) break;
   }
  }
 }
 return {moves:best,nodes:Math.min(spent,nodes)};
}

// ---- views: whole-cube rotations + inverse ----
const NORMALS=[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
function faceletPos(face,r,c){ if(face===0) return [c-1,1,r-1]; if(face===1) return [1,1-r,1-c]; if(face===2) return [c-1,1-r,1]; if(face===3) return [c-1,-1,1-r]; if(face===4) return [-1,1-r,c-1]; return [1-c,1-r,-1]; }
const ROTATIONS=[];
{
 const key=(p,n)=>p.join(',')+'|'+n.join(','); const idxByKey=new Map();
 for(let f=0;f<6;f++) for(let r=0;r<3;r++) for(let c=0;c<3;c++) idxByKey.set(key(faceletPos(f,r,c),NORMALS[f]),f*9+r*3+c);
 const faceFromNormal=n=>NORMALS.findIndex(m=>m[0]===n[0]&&m[1]===n[1]&&m[2]===n[2]);
 for(const perm of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]) for(let mask=0;mask<8;mask++){
  const signs=[(mask&1)?-1:1,(mask&2)?-1:1,(mask&4)?-1:1]; let inv=0; for(let i=0;i<3;i++) for(let j=i+1;j<3;j++) if(perm[i]>perm[j]) inv++;
  if(((inv%2?-1:1)*signs[0]*signs[1]*signs[2])!==1) continue;
  const apply=v=>[signs[0]*v[perm[0]],signs[1]*v[perm[1]],signs[2]*v[perm[2]]];
  const fperm=new Array(54);
  for(let f=0;f<6;f++) for(let r=0;r<3;r++) for(let c=0;c<3;c++) fperm[idxByKey.get(key(apply(faceletPos(f,r,c)),apply(NORMALS[f])))]=f*9+r*3+c;
  const moveMap=new Array(18);
  for(let m=0;m<18;m++){ const n=NORMALS[(m/3)|0]; const nOrig=[0,0,0]; for(let i=0;i<3;i++) nOrig[perm[i]]=signs[i]*n[i]; moveMap[m]=faceFromNormal(nOrig)*3+(m%3); }
  ROTATIONS.push({perm,signs,fperm,moveMap,axisKey:perm[1]+':'+signs[1]});
 }
}
const AXIS_VIEWS=[]; { const seen=new Set(); for(const rot of ROTATIONS){ if(!seen.has(rot.axisKey)){ seen.add(rot.axisKey); AXIS_VIEWS.push(rot); } } }
function rotateFacelets(s,rot){ const out=new Array(54); for(let i=0;i<54;i++) out[i]=s[rot.fperm[i]]; const map={}; for(let f=0;f<6;f++) map[out[f*9+4]]=FACES[f]; return out.map(ch=>map[ch]).join(''); }
function invertCube(cube){ const d=new Cube(); for(let i=0;i<8;i++) d.cp[cube.cp[i]]=i; for(let t=0;t<8;t++) d.co[t]=(3-cube.co[d.cp[t]])%3; for(let i=0;i<12;i++) d.ep[cube.ep[i]]=i; for(let t=0;t<12;t++) d.eo[t]=cube.eo[d.ep[t]]%2; return d; }
function invertMoves(moves){ return moves.slice().reverse().map(m=>{ const p=m%3; return ((m/3)|0)*3+(p===1?1:(p===0?2:0)); }); }

function solveBase(facelets){
 initTables();
 const orig=Cube.fromFacelets(facelets);
 if(!orig) return null;
 if(orig.isSolved()) return {orig,views:[],ordered:[],best:[],nodes:0};
 const views=[];
 for(const rot of AXIS_VIEWS) for(const inv of [false,true]){
  let cube=Cube.fromFacelets(rotateFacelets(facelets,rot)); if(!cube) continue; if(inv) cube=invertCube(cube);
  views.push({rot,inv,cube,firstLen:99});
 }
 const state={orig,views,ordered:[],best:null,nodes:0};
 const toOriginal=(mv,rot,inv)=>{ let m=mv; if(inv) m=invertMoves(m); const cand=m.map(x=>rot.moveMap[x]); const chk=orig.clone(); chk.apply(cand); return chk.isSolved()?cand:null; };
 state.toOriginal=toOriginal;
 state.consider=(mv,rot,inv)=>{ if(!mv) return false; const cand=toOriginal(mv,rot,inv); if(cand&&(!state.best||cand.length<state.best.length)){ state.best=cand; return true; } return false; };
 for(const v of views){ const r=solveView(v.cube,{maxLength:22,nodes:1000000,first:true}); state.nodes+=r.nodes; if(r.moves){ const cand=toOriginal(r.moves,v.rot,v.inv); if(cand){ v.firstLen=cand.length; if(!state.best||cand.length<state.best.length) state.best=cand; } } }
 if(!state.best){ const r=solveView(orig,{maxLength:30,nodes:20000000,first:true}); state.nodes+=r.nodes; if(r.moves) state.best=r.moves; }
 if(!state.best) return state;
 state.ordered=views.slice().sort((a,b)=>a.firstLen-b.firstLen);
 const rounds=[{per:400000,views:12,first:true},{per:1200000,views:6,first:true},{per:3000000,views:3,first:false}];
 for(const round of rounds){
  if(state.best.length<=15) break;
  for(const v of state.ordered.slice(0,round.views)){
   if(state.best.length<=15) break;
   const r=solveView(v.cube,{maxLength:state.best.length-1,nodes:round.per,first:round.first}); state.nodes+=r.nodes;
   state.consider(r.moves,v.rot,v.inv);
  }
 }
 return state;
}
function improveExtra(state, phases, allowance){
 // phases: [{per, views}] applied in order; allowance caps extra nodes for this call (checked between view searches)
 let used=0;
 for(const ph of phases){
  if(!state.best||state.best.length<20) break;
  for(const v of state.ordered.slice(0,ph.views)){
   if(state.best.length<20) break;
   if(used>=allowance) return used;
   const budget=Math.min(ph.per, allowance-used);
   const r=solveView(v.cube,{maxLength:state.best.length-1,nodes:budget,first:true}); state.nodes+=r.nodes; used+=r.nodes;
   state.consider(r.moves,v.rot,v.inv);
  }
 }
 return used;
}
function solveSet(faceletsList, totalCap=430000000){
 initTables();
 const states=faceletsList.map(solveBase);
 let used=0; for(const st of states) used+=st?st.nodes:0;
 const order=states.map((st,i)=>({st,i})).filter(x=>x.st&&x.st.best&&x.st.best.length>=20).sort((a,b)=>b.st.best.length-a.st.best.length||a.i-b.i);
 const phaseA=[{per:4000000,views:12}];
 for(const {st} of order){ if(used>=totalCap) break; used+=improveExtra(st,phaseA,totalCap-used); }
 const order2=states.map((st,i)=>({st,i})).filter(x=>x.st&&x.st.best&&x.st.best.length>=20).sort((a,b)=>b.st.best.length-a.st.best.length||a.i-b.i);
 const phaseB=[{per:10000000,views:4}];
 for(const {st} of order2){ if(used>=totalCap) break; used+=improveExtra(st,phaseB,totalCap-used); }
 return states.map(st=>({moves:st?st.best:null,nodes:st?st.nodes:0}));
}
function solveOne(facelets, budgetScale=1){
 const [r]=solveSet([facelets], Math.floor(43000000*budgetScale));
 return r;
}

// ---- entry point: answer every instance under /input (MAKEFUN_INPUT_DIR for local runs) ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
const ids = readdirSync(I).sort();
const faceletsList = ids.map((id) => readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
const results = solveSet(faceletsList);
ids.forEach((id, i) => {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (results[i].moves ?? []).map(moveName).join(' ') + '\n');
});
