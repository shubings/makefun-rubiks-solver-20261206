import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
// Rubik's cube solver: Kociemba two-phase search with multi-axis views, stronger phase-2 pruning
// (full corner / UD-edge permutation x slice tables), a flip+twist phase-1 table, heuristic move
// ordering and phase-1 leaves ordered by phase-2 lower bound. v3 adds: a corner-permutation x
// slice-combination projection table used as an admissible phase-1 pruning heuristic, cached
// phase-1 leaf enumeration per view (enumerated once, reused across improvement rounds), phase-2
// tries in leaf batches with proven-failure caching, and set-level budget allocation in
// breadth-first passes over the hardest cubes. Cubie model and two-phase coordinates derived from
// cubejs 1.3.2 (MIT, Copyright (c) 2013-2017 Petri Lehtinen, Copyright (c) 2018 Ludovic
// Fernandez) as ported in the competition kit's baseline; search driver, tables and views are
// this entry's own. Deterministic: budgets count search nodes, never the clock.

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
const CNKT=(()=>{ const t=[]; for(let n=0;n<=12;n++){ t.push(new Array(13).fill(0)); t[n][0]=1; t[n][n]=1; for(let k=1;k<n;k++) t[n][k]=t[n-1][k-1]+t[n-1][k]; } return t; })();
const Cnk=(n,k)=>(k<0||k>n)?0:CNKT[n][k];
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
const POP8=new Uint8Array(256); for(let i=0;i<256;i++) POP8[i]=(i&1)+POP8[i>>1];
function rank8(p){ let r=0,mask=0; for(let i=0;i<8;i++){ const v=p[i]; r+=(v-POP8[mask&((1<<v)-1)])*FACT[7-i]; mask|=1<<v; } return r; }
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
 { // cornerPerm x sliceCombo all-move projection distance (admissible heuristic for phase-1 pruning)
   const scm=new Int32Array(495*18); for(let co=0;co<495;co++) for(let m=0;m<18;m++) scm[co*18+m]=(T.FRtoBR[co*24*18+m]/24)|0;
   T.sliceComboMove=scm;
   const size=40320*495, tab=new Uint8Array(size).fill(255), q=new Int32Array(size);
   const moveAs=new Int32Array(40320*18); for(let i=0;i<40320*18;i++) moveAs[i]=T.cornerPerm[i]*495;
   let h=0,tl=0; tab[0]=0; q[tl++]=0;
   while(h<tl){ const i=q[h++]; const d=tab[i]+1; const a=(i/495)|0, b=i-a*495, ab=a*18, bb=b*18;
    for(let m=0;m<18;m++){ const j=moveAs[ab+m]+scm[bb+m]; if(tab[j]===255){ tab[j]=d; q[tl++]=j; } } }
   T.cornerSliceCombo=tab;
 }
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

// ---- v3: cached phase-1 leaves per view + set-level budget allocation ----
// Phase-2 search from one phase-1 leaf: finds any completion of total length <= target.
// budget: {spent, cap, leafCap, stop}. On exhaustive failure records leaf.proven = togo
// (phase-2 distance from this leaf exceeds togo), so later rounds skip re-trying it.
function phase2Search(leaf, d1, target, path, budget){
 const tURDF=T.URtoDF,tURF=T.URFtoDLF,tFR=T.FRtoBR,tCP=T.cornerPerm,tEP=T.edgeUDPerm;
 const pSUD=T.sliceURtoDFParity,pSURF=T.sliceURFtoDLFParity,pCS=T.cornerSlice,pES=T.edgeSlice;
 let leafSpent0=budget.spent, leafStop=false, foundLen=0;
 const candMStack=phase2Search._cm||(phase2Search._cm=Array.from({length:64},()=>new Int8Array(18)));
 const candDStack=phase2Search._cd||(phase2Search._cd=Array.from({length:64},()=>new Int8Array(18)));
 const chU=phase2Search._cu||(phase2Search._cu=Array.from({length:64},()=>new Int32Array(18)));
 const chC=phase2Search._cc||(phase2Search._cc=Array.from({length:64},()=>new Int32Array(18)));
 const chF=phase2Search._cf||(phase2Search._cf=Array.from({length:64},()=>new Int32Array(18)));
 const chP=phase2Search._cp||(phase2Search._cp=Array.from({length:64},()=>new Int32Array(18)));
 const chE=phase2Search._ce||(phase2Search._ce=Array.from({length:64},()=>new Int32Array(18)));
 const chPa=phase2Search._cpa||(phase2Search._cpa=Array.from({length:64},()=>new Int8Array(18)));
 function p2(depth,togo,urtodf,urftodlf,frtobr,parity,cp8,ep8,last){
  if(++budget.spent>budget.cap){ budget.stop=true; return false; }
  if(budget.spent-leafSpent0>budget.leafCap){ leafStop=true; return false; }
  let d=pSUD[(urtodf*24+frtobr)*2+parity]; { const x=pSURF[(urftodlf*24+frtobr)*2+parity]; if(x>d)d=x; const y=pCS[cp8*24+frtobr]; if(y>d)d=y; const z=pES[ep8*24+frtobr]; if(z>d)d=z; }
  if(d===0){ foundLen=depth; return true; }
  if(d>togo) return false;
  const next=NEXT2[last]; const candM=candMStack[depth], candD=candDStack[depth];
  const cU=chU[depth], cC=chC[depth], cF=chF[depth], cP=chP[depth], cE=chE[depth], cPa=chPa[depth];
  let n=0;
  for(let k=0;k<next.length;k++){ const m=next[k];
   const nu=tURDF[urtodf*18+m], nc=tURF[urftodlf*18+m], nf=tFR[frtobr*18+m], npa=PARITY_MOVE[parity][m], ncp=tCP[cp8*18+m], nep=tEP[ep8*18+m];
   let cd=pSUD[(nu*24+nf)*2+npa]; { const x=pSURF[(nc*24+nf)*2+npa]; if(x>cd)cd=x; const y=pCS[ncp*24+nf]; if(y>cd)cd=y; const z=pES[nep*24+nf]; if(z>cd)cd=z; }
   if(cd<=togo-1){ candM[n]=m; candD[n]=cd; cU[n]=nu; cC[n]=nc; cF[n]=nf; cPa[n]=npa; cP[n]=ncp; cE[n]=nep; n++; } }
  for(let k=0;k<n;k++){ const m=candM[k]; path[depth]=m; if(p2(depth+1,togo-1,cU[k],cC[k],cF[k],cPa[k],cP[k],cE[k],(m/3)|0)) return true; if(budget.stop||leafStop) return false; }
  return false;
 }
 for(let i=0;i<d1;i++) path[i]=leaf.p[i];
 leafSpent0=budget.spent; leafStop=false;
 const togo=target-d1;
 if(p2(d1,togo,leaf.urtodf,leaf.urftodlf,leaf.frtobr,leaf.parity,leaf.cp8,leaf.ep8,leaf.last)) return foundLen;
 if(!leafStop&&!budget.stop) leaf.proven=Math.max(leaf.proven||0,togo);
 return 0;
}
function makeState(facelets){
 initTables();
 const orig=Cube.fromFacelets(facelets);
 if(!orig) return null;
 const state={orig,views:[],groups:[],best:null,nodes:0,path:new Int8Array(64)};
 if(orig.isSolved()){ state.best=[]; return state; }
 const groupByKey=new Map();
 for(const rot of AXIS_VIEWS) for(const inv of [false,true]){
  let cube=Cube.fromFacelets(rotateFacelets(facelets,rot)); if(!cube) continue; if(inv) cube=invertCube(cube);
  const view={rot,inv,cube,firstLen:99,cache:{},idx:state.views.length};
  const gkey=rot.perm[1]+'|'+(inv?1:0);
  let g=groupByKey.get(gkey);
  if(!g){ g={views:[],leaves:{},flip0:COORD.flip.get(cube),twist0:COORD.twist.get(cube),frtobr0:COORD.FRtoBR.get(cube),cp8s:[],d1min:0,shared:true,lb:99};
   g.slice0=(g.frtobr0/24)|0;
   let d=T.sliceFlip[g.flip0*495+g.slice0]; { const x=T.sliceTwist[g.twist0*495+g.slice0]; if(x>d)d=x; const y=T.flipTwist[g.flip0*2187+g.twist0]; if(y>d)d=y; }
   g.d1min=d;
   groupByKey.set(gkey,g); state.groups.push(g);
  } else if(COORD.flip.get(cube)!==g.flip0||COORD.twist.get(cube)!==g.twist0||((COORD.FRtoBR.get(cube)/24)|0)!==g.slice0){ g.shared=false; }
  g.cp8s.push(rank8(cube.cp));
  view.group=g; g.views.push(view); state.views.push(view);
 }
 // Views sharing phase-1 coordinates would share one leaf enumeration; in practice the
 // sign-pair rotations do not preserve (flip,twist,slice), so groups split to single views.
 const groups=[];
 for(const g of state.groups){
  if(g.shared||g.views.length<2){ groups.push(g); continue; }
  for(const v of g.views){ const ng={views:[v],leaves:{},flip0:COORD.flip.get(v.cube),twist0:COORD.twist.get(v.cube),frtobr0:COORD.FRtoBR.get(v.cube),cp8s:[rank8(v.cube.cp)],d1min:0,shared:true,lb:99};
   ng.slice0=(ng.frtobr0/24)|0; let d=T.sliceFlip[ng.flip0*495+ng.slice0]; { const x=T.sliceTwist[ng.twist0*495+ng.slice0]; if(x>d)d=x; const y=T.flipTwist[ng.flip0*2187+ng.twist0]; if(y>d)d=y; } ng.d1min=d;
   v.group=ng; groups.push(ng); }
 }
 state.groups=groups;
 const toOriginal=(mv,rot,inv)=>{ let m=mv; if(inv) m=invertMoves(m); const cand=m.map(x=>rot.moveMap[x]); const chk=orig.clone(); chk.apply(cand); return chk.isSolved()?cand:null; };
 state.toOriginal=toOriginal;
 state.consider=(mv,rot,inv)=>{ if(!mv) return false; const cand=toOriginal(mv,rot,inv); if(cand&&(!state.best||cand.length<state.best.length)){ state.best=cand; return true; } return false; };
 // first solutions via the classic per-view search (proven), 1M nodes per view
 for(const v of state.views){ const r=solveView(v.cube,{maxLength:22,nodes:1000000,first:true}); state.nodes+=r.nodes; if(r.moves){ const cand=toOriginal(r.moves,v.rot,v.inv); if(cand){ v.firstLen=cand.length; if(!state.best||cand.length<state.best.length) state.best=cand; } } }
 if(!state.best){ const r=solveView(orig,{maxLength:30,nodes:20000000,first:true}); state.nodes+=r.nodes; if(r.moves) state.best=r.moves; }
 state.ordered=state.views.slice().sort((a,b)=>a.firstLen-b.firstLen||a.idx-b.idx);
 return state;
}
// Recursive phase-1 enumeration at exact depth d1 for one view group; leaf paths are cached in
// g.leaves[d1] and reused by every later improvement round. Prunes: dist1<=togo and
// depth+cornerSliceCombo<=target (admissible: the projection distance lower-bounds the true
// remaining distance, so no solution of total length <=target is cut). Children at shallow
// depth are bucketed by resulting dist1 so promising leaves surface early. Atomic per call:
// if the budget stops mid-group, partial leaves are discarded and re-enumerated next call.
// batchCb(batchPaths) optional: called per 256 leaves; return false to stop enumeration early.
function enumerateGroup(state,g,d1,target,budget,batchCb){
 if(g.leaves[d1]&&g.leaves[d1].done) return true;
 const tFlip=T.flip,tTwist=T.twist,tCP=T.cornerPerm,scm=T.sliceComboMove,hC=T.cornerSliceCombo;
 const pSF=T.sliceFlip,pST=T.sliceTwist,pFT=T.flipTwist;
 const path=state.path;
 const leaves=[]; g.leaves[d1]=leaves;
 let batchStart=0, completed=true, batchStop=false;
 const cp8s=g.cp8s;
 const ordArr=enumerateGroup._ord||(enumerateGroup._ord=Array.from({length:64},()=>new Int8Array(18)));
 const b1Arr=enumerateGroup._b1||(enumerateGroup._b1=Array.from({length:64},()=>new Int8Array(18)));
 const b2Arr=enumerateGroup._b2||(enumerateGroup._b2=Array.from({length:64},()=>new Int8Array(18)));
 let spent=budget.spent; const cap=budget.cap;
 function dfs(depth,togo,flip,twist,slice,cp8,last){
  if(++spent>cap){ completed=false; return; }
  let d=pSF[flip*495+slice]; { const x=pST[twist*495+slice]; if(x>d)d=x; const y=pFT[flip*2187+twist]; if(y>d)d=y; }
  if(togo===0){
   if(d===0&&(depth===0||!IN_MOVES2[path[depth-1]])){
    leaves.push(path.slice(0,depth));
    if(batchCb&&leaves.length-batchStart>=256){ const batch=leaves.slice(batchStart); batchStart=leaves.length; budget.spent=spent; if(batchCb(batch)===false){ completed=false; batchStop=true; } spent=budget.spent; if(budget.stop) completed=false; }
   }
   return;
  }
  if(d>togo) return;
  if(depth+hC[cp8*495+slice]>target) return;
  const next=NEXT1[last];
  if(depth>6){
   for(let k=0;k<next.length;k++){ const m=next[k]; path[depth]=m;
    dfs(depth+1,togo-1,tFlip[flip*18+m],tTwist[twist*18+m],scm[slice*18+m],tCP[cp8*18+m],(m/3)|0);
    if(spent>cap||batchStop) return;
   }
   return;
  }
  const om=ordArr[depth], b1=b1Arr[depth], b2=b2Arr[depth];
  let n0=0,n1=0,n2=0;
  for(let k=0;k<next.length;k++){ const m=next[k];
   const nf=tFlip[flip*18+m], nt=tTwist[twist*18+m], ns=scm[slice*18+m];
   let dd=pSF[nf*495+ns]; { const x=pST[nt*495+ns]; if(x>dd)dd=x; const y=pFT[nf*2187+nt]; if(y>dd)dd=y; }
   if(dd>togo-1) continue;
   if(dd<d) om[n0++]=m; else if(dd===d) b1[n1++]=m; else b2[n2++]=m;
  }
  for(let k=0;k<n1;k++) om[n0+k]=b1[k];
  for(let k=0;k<n2;k++) om[n0+n1+k]=b2[k];
  const n=n0+n1+n2;
  for(let k=0;k<n;k++){ const m=om[k]; path[depth]=m;
   dfs(depth+1,togo-1,tFlip[flip*18+m],tTwist[twist*18+m],scm[slice*18+m],tCP[cp8*18+m],(m/3)|0);
   if(spent>cap||batchStop) return;
  }
 }
 // The tree depends on the view's cp8 only through hC pruning. Groups are single-view after
 // the split in makeState; the multi-cp8 loop is a safety net that merges per-cp8 enumerations.
 if(cp8s.length===1){
  dfs(0,d1,g.flip0,g.twist0,g.slice0,cp8s[0],6);
 } else {
  const seen=new Set();
  for(const c0 of cp8s){
   const before=leaves.length;
   dfs(0,d1,g.flip0,g.twist0,g.slice0,c0,6);
   for(let i=leaves.length-1;i>=before;i--){ const key=leaves[i].join(','); if(seen.has(key)) leaves.splice(i,1); else seen.add(key); }
   if(spent>cap||batchStop) break;
  }
 }
 budget.spent=spent;
 if(spent>cap) budget.stop=true;
 if(completed&&spent<=cap) leaves.done=true;
 if(batchCb&&leaves.length>batchStart&&!budget.stop&&!batchStop){ const batch=leaves.slice(batchStart); batchCb(batch); }
 return completed;
}
// Per-view phase-2 data for the group's leaves at d1 (phase-2 coordinates + lower bound),
// sorted by lower bound; cached on the view unless pathsOverride (a fresh batch) is given.
function viewLeaves(state,v,d1,pathsOverride){
 if(!pathsOverride&&v.cache[d1]) return v.cache[d1];
 const g=v.group; const paths=pathsOverride||g.leaves[d1]||[];
 const tURF=T.URFtoDLF,tFR=T.FRtoBR,tURUL=T.URtoUL,tUBDF=T.UBtoDF,tCP=T.cornerPerm,tMerge=T.merge;
 const pSUD=T.sliceURtoDFParity,pSURF=T.sliceURFtoDLFParity,pCS=T.cornerSlice,pES=T.edgeSlice;
 const cube=v.cube;
 const urftodlf0=COORD.URFtoDLF.get(cube), frtobr0=COORD.FRtoBR.get(cube), urtoul0=COORD.URtoUL.get(cube), ubtodf0=COORD.UBtoDF.get(cube), parity0=cornerParity(cube), cp80=rank8(cube.cp);
 const ep0=cube.ep.slice();
 const epTmp=new Int8Array(12), epTmp2=new Int8Array(12);
 const out=[];
 for(let li=0;li<paths.length;li++){
  const p=paths[li];
  let urftodlf=urftodlf0, frtobr=frtobr0, urtoul=urtoul0, ubtodf=ubtodf0, parity=parity0, cp8=cp80;
  for(let t=0;t<12;t++) epTmp[t]=ep0[t];
  for(let i=0;i<d1;i++){ const m=p[i]; urftodlf=tURF[urftodlf*18+m]; frtobr=tFR[frtobr*18+m]; urtoul=tURUL[urtoul*18+m]; ubtodf=tUBDF[ubtodf*18+m]; parity=PARITY_MOVE[parity][m]; cp8=tCP[cp8*18+m]; const src=SRC_E[m]; for(let t=0;t<12;t++) epTmp2[t]=epTmp[src[t]]; for(let t=0;t<12;t++) epTmp[t]=epTmp2[t]; }
  const urtodf=tMerge[urtoul*336+ubtodf];
  const ep8=rank8(epTmp);
  let d2min=pSUD[(urtodf*24+frtobr)*2+parity]; { const x=pSURF[(urftodlf*24+frtobr)*2+parity]; if(x>d2min)d2min=x; const y=pCS[cp8*24+frtobr]; if(y>d2min)d2min=y; const z=pES[ep8*24+frtobr]; if(z>d2min)d2min=z; }
  out.push({p,urtodf,urftodlf,frtobr,parity,cp8,ep8,d2min,last:d1===0?6:(p[d1-1]/3)|0,li});
 }
 out.sort((a,b)=>a.d2min-b.d2min||a.li-b.li);
 if(!pathsOverride) v.cache[d1]=out;
 return out;
}
// Try to beat state.best using one group's leaves at depth d1. Leaf-cap passes widen the
// per-leaf phase-2 budget; leaves proven too far for the target are skipped.
function tryGroupAtD1(state,g,d1,budget,pathsOverride){
 const target=state.best.length-1;
 const leafCaps=[60000,400000,3000000];
 const viewData=g.views.map(v=>{ const lv=viewLeaves(state,v,d1,pathsOverride); return {v,lv,lb:lv.length?d1+lv[0].d2min:99}; }).sort((a,b)=>a.lb-b.lb||a.v.idx-b.v.idx);
 for(const {v,lb} of viewData){ if(lb<g.lb) g.lb=lb; }
 for(const cap of leafCaps){
  budget.leafCap=cap;
  for(const {v,lv,lb} of viewData){
   if(budget.stop) return false;
   if(lb>target) continue;
   for(const leaf of lv){
    if(budget.stop) return false;
    if(d1+leaf.d2min>target) break;
    if((leaf.proven||0)>=target-d1) continue;
    const foundLen=phase2Search(leaf,d1,target,state.path,budget);
    if(foundLen>0){
     const mv=Array.from(state.path.subarray(0,foundLen));
     if(state.consider(mv,v.rot,v.inv)) return true;
    }
   }
  }
 }
 return false;
}
// Improve one cube: enumerate phase-1 leaves up to d1max (cached), trying phase-2 completions
// after each group; at d1>=12 leaves are tried in batches during enumeration so an improvement
// stops the enumeration early. Restarts with the tighter target after each improvement.
function improveCube(state,d1max,allowance){
 if(!state||!state.best||state.best.length<=15) return 0;
 const budget={spent:0,cap:allowance,leafCap:60000,stop:false};
 let improved=true;
 while(improved&&!budget.stop){
  improved=false;
  const target=state.best.length-1;
  for(let d1=0;d1<=d1max&&!budget.stop;d1++){
   const groups=state.groups.slice().sort((a,b)=>a.lb-b.lb);
   for(const g of groups){
    if(budget.stop) break;
    if(d1<g.d1min) continue;
    if(d1>=12&&!(g.leaves[d1]&&g.leaves[d1].done)){
     let batchImproved=false;
     enumerateGroup(state,g,d1,target,budget,(batch)=>{
      if(tryGroupAtD1(state,g,d1,budget,batch)){ batchImproved=true; return false; }
      return !budget.stop;
     });
     if(batchImproved){ improved=true; break; }
     if(g.leaves[d1]&&g.leaves[d1].done){ if(tryGroupAtD1(state,g,d1,budget)){ improved=true; break; } }
    } else {
     enumerateGroup(state,g,d1,target,budget,null);
     if(tryGroupAtD1(state,g,d1,budget)){ improved=true; break; }
    }
   }
   if(improved) break;
  }
 }
 state.nodes+=budget.spent;
 return budget.spent;
}
// Deep round: d1=13 enumeration with batch phase-2 tries (only pays off for cubes stuck >=19).
function improveCubeDeep(state,allowance){
 if(!state||!state.best||state.best.length<=15) return 0;
 const budget={spent:0,cap:allowance,leafCap:400000,stop:false};
 const d1=13;
 const target=state.best.length-1;
 let improved=false;
 const groups=state.groups.slice().sort((a,b)=>a.lb-b.lb);
 for(const g of groups){
  if(budget.stop||improved) break;
  if(d1<g.d1min) continue;
  enumerateGroup(state,g,d1,target,budget,(batch)=>{
   if(tryGroupAtD1(state,g,d1,budget,batch)){ improved=true; return false; }
   return !budget.stop;
  });
 }
 state.nodes+=budget.spent;
 return budget.spent;
}
// Set-level allocation: breadth-first passes over the hardest cubes first, so every hard cube
// gets its d1=12 enumeration started before any cube burns budget proving no improvement.
function solveSet(faceletsList,totalCap=105000000){
 initTables();
 const states=faceletsList.map(makeState);
 let used=0; for(const st of states) used+=st?st.nodes:0;
 const orderCubes=(minLen)=>states.map((st,i)=>({st,i})).filter(x=>x.st&&x.st.best&&x.st.best.length>=minLen).sort((a,b)=>b.st.best.length-a.st.best.length||a.i-b.i);
 const pass=(minLen,fn,allow)=>{ for(const {st} of orderCubes(minLen)){ if(used>=totalCap) return; used+=fn(st,Math.min(totalCap-used,allow)); } };
 pass(17,(st,a)=>improveCube(st,11,a),4000000);
 for(let r=0;r<8&&used<totalCap*0.6;r++) pass(19,(st,a)=>improveCube(st,12,a),4000000);
 pass(20,(st,a)=>improveCubeDeep(st,a),5000000);
 for(let r=0;r<6&&used<totalCap*0.85;r++) pass(18,(st,a)=>improveCube(st,12,a),5000000);
 pass(19,(st,a)=>improveCubeDeep(st,a),6000000);
 for(let r=0;r<8&&used<totalCap;r++) pass(17,(st,a)=>improveCube(st,12,a),6000000);
 return states.map(st=>({moves:st?st.best:null,nodes:st?st.nodes:0}));
}
function solveOne(facelets,budgetScale=1){
 const [r]=solveSet([facelets],Math.floor(10500000*budgetScale));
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
