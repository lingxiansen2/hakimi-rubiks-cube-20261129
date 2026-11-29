import{mkdirSync as mkd,readdirSync as rdd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join}from'node:path';

const u8=n=>new Uint8Array(n),u16=n=>new Uint16Array(n),i32=n=>new Int32Array(n),F='URFDLB';
const CF=[8,9,20,6,18,38,0,36,47,2,45,11,29,26,15,27,44,24,33,53,42,35,17,51];
const EF=[5,10,7,19,3,37,1,46,32,16,28,25,30,43,34,52,23,12,21,41,50,39,48,14];
const CC=['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'],EC=['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];
const dec=(s,n)=>s?Uint8Array.from(s,c=>parseInt(c,36)):u8(n);
const idC=()=>({cp:dec('01234567',8),co:u8(8),ep:dec('0123456789ab',12),eo:u8(12),mr:0});
const mk=(cp,co,ep,eo='',mr=0)=>({cp:dec(cp,8),co:dec(co,8),ep:dec(ep,12),eo:dec(eo,12),mr});
const B=[mk('30124567','','3012456789ab'),mk('41207563','20011002','8123b56749a0'),mk('15230467','12002100','0923486715ab','010001001100'),
  mk('01235674','','0123567489ab'),mk('02634157','01200210','01a34597826b'),mk('01374526','00120021','012b456a8937','000100010011')];
const URF3=mk('04513762','12122121','18593b7a0462','101010101111');

const mul=(a,b)=>{
  const r=idC();
  for(let i=0;i<8;i++){const f=b.cp[i];r.cp[i]=a.cp[f];r.co[i]=((b.mr&&a.co[f]?3-a.co[f]:a.co[f])+b.co[i])%3;}
  for(let i=0;i<12;i++){const f=b.ep[i];r.ep[i]=a.ep[f];r.eo[i]=a.eo[f]^b.eo[i];}
  r.mr=a.mr^b.mr;return r;
};
const inv=a=>{
  const r=idC();
  for(let i=0;i<8;i++)r.cp[a.cp[i]]=i;
  for(let i=0;i<8;i++){const o=a.co[r.cp[i]];r.co[i]=a.mr?o:(3-o)%3;}
  for(let i=0;i<12;i++)r.ep[a.ep[i]]=i;
  for(let i=0;i<12;i++)r.eo[i]=a.eo[r.ep[i]];
  r.mr=a.mr;return r;
};
const cj=(s,a,si)=>mul(mul(s,a),si),cs=(k,a)=>cj(SY[k],a,SI[k]);
const parse=s=>{
  const r=idC();
  for(let i=0;i<8;i++){let o=0;while(s[CF[i*3+o]]!=='U'&&s[CF[i*3+o]]!=='D')o++;const a=s[CF[i*3+o]],b=s[CF[i*3+(o+1)%3]],d=s[CF[i*3+(o+2)%3]];r.cp[i]=CC.findIndex(x=>x[0]===a&&x[1]===b&&x[2]===d);r.co[i]=o;}
  for(let i=0;i<12;i++){const a=s[EF[i*2]],b=s[EF[i*2+1]];let j=EC.findIndex(x=>x[0]===a&&x[1]===b),o=0;if(j<0){j=EC.findIndex(x=>x[0]===b&&x[1]===a);o=1;}r.ep[i]=j;r.eo[i]=o;}
  return r;
};

const SY=[];
{const s0=mk('54761032','','6547210398ba'),s1=mk('30127456','','30127456b89a','000000001111'),s2=mk('10325476','','2103654798ba','',1);for(let i=0,a=idC();i<2;i++,a=mul(a,s0))for(let j=0,b=a;j<4;j++,b=mul(b,s1))for(let k=0,c=b;k<2;k++,c=mul(c,s2))SY.push(c);}
const SI=SY.map(inv),ii=SI.map(x=>SY.findIndex(y=>y.cp.every((v,i)=>v===x.cp[i])));
const CNK=Array.from({length:13},(_,n)=>{const r=i32(13);r[0]=1;for(let k=1;k<=n;k++)r[k]=(r[k-1]*(n-k+1))/k;return r;});
const gO=(a,n,b)=>{let x=0;for(let i=0;i<n;i++)x=x*b+a[i];return x;};
const sO=(a,n,b,v)=>{let s=0;for(let i=n-1;i>=0;i--){a[i]=v%b;s+=a[i];v=(v/b)|0;}a[n]=(b-s%b)%b;};
const tv=i32(8),av=i32(8);
const gP=(a,l,st,k)=>{let x=0,r=k,p=0,b=0;for(let j=0;j<l;j++){const v=a[j]-st;if(v>=0&&v<k){x+=CNK[l-1-j][r--];tv[p++]=v;}}for(let i=0;i<k;i++){let v=0;for(let j=i+1;j<k;j++)if(tv[j]<tv[i])v++;b=b*(k-i)+v;}return x*(k===4?24:40320)+b;};
const sP=(a,l,st,k,idx)=>{const f=k===4?24:40320;let b=idx%f,x=(idx/f)|0,r=k;for(let i=k-1;i>=0;i--){tv[i]=b%(k-i);b=(b/(k-i))|0;}for(let i=0;i<k;i++)av[i]=i;for(let i=0;i<k;i++){const d=tv[i];tv[i]=av[d]+st;for(let j=d;j<k-1-i;j++)av[j]=av[j+1];}a.fill(255);for(let j=0;j<l&&r>0;j++){const c=CNK[l-1-j][r];if(x>=c){x-=c;a[j]=tv[k-r--];}}};

const MV=[];for(let f=0;f<6;f++)for(let p=0,c=idC();p<3;p++)MV.push(c=mul(c,B[f]));
const P2=[0,1,2,9,10,11,4,7,13,16],IP2=u8(18);for(const m of P2)IP2[m]=1;
const tm=u16(2187*18),fm=u16(2048*18),ssm=u16(11880*18),sm=u16(495*18),cm18=u16(40320*18),cm=u16(40320*10),em=u16(40320*10),spm=u8(24*10);
{
  const c=idC(),o=u8(8),ap=(a,v)=>{for(let j=0;j<8;j++)o[j]=a[v[j]];return gP(o,8,0,8);};
  for(let i=0;i<2187;i++){sO(c.co,7,3,i);for(let m=0;m<18;m++)tm[i*18+m]=gO(mul(c,MV[m]).co,7,3);}
  for(let i=0;i<2048;i++){sO(c.eo,11,2,i);for(let m=0;m<18;m++)fm[i*18+m]=gO(mul(c,MV[m]).eo,11,2);}
  for(let i=0;i<11880;i++){sP(c.ep,12,8,4,i);for(let m=0;m<18;m++)ssm[i*18+m]=gP(mul(c,MV[m]).ep,12,8,4);}
  for(let i=0;i<495;i++)for(let m=0;m<18;m++)sm[i*18+m]=(ssm[i*432+m]/24)|0;
  for(let i=0;i<24;i++)for(let k=0;k<10;k++)spm[i*10+k]=ssm[i*18+P2[k]];
  for(let i=0;i<40320;i++){
    sP(c.cp,8,0,8,i);for(let m=0;m<18;m++)cm18[i*18+m]=ap(c.cp,MV[m].cp);for(let k=0;k<10;k++)cm[i*10+k]=cm18[i*18+P2[k]];
    sP(c.ep,8,0,8,i);for(let k=0;k<10;k++)em[i*10+k]=ap(c.ep,MV[P2[k]].ep);
  }
}

const q=i32(11e5),bfs=(n,n2,m1,m2,nm)=>{
  const pr=u8(n).fill(255);pr[0]=0;let h=0,t=1;q[0]=0;
  while(h<t){const s=q[h++],d=pr[s]+1,o1=((s/n2)|0)*nm,o2=(s%n2)*nm;for(let m=0;m<nm;m++){const ns=m1[o1+m]*n2+m2[o2+m];if(pr[ns]===255){pr[ns]=d;q[t++]=ns;}}}
  return pr;
};
const fsp=bfs(2048*495,495,fm,sm,18),tsp=bfs(2187*495,495,tm,sm,18),csp=bfs(40320*24,24,cm,spm,10),esp=bfs(40320*24,24,em,spm,10);

const twS=u16(2187*16),fs2c=i32(2048*495).fill(-1),c2fs=i32(64430),cSf=u16(64430);let nCl=0;
{
  const c=idC(),slS=u16(495*16),slF=u16(495*16),flS=u16(2048*16);
  for(let i=0;i<2187;i++){sO(c.co,7,3,i);for(let s=0;s<16;s++)twS[i*16+s]=gO(cs(s,c).co,7,3);}
  for(let sl=0;sl<495;sl++){const cc=idC();sP(cc.ep,12,8,4,sl*24);for(let s=0;s<16;s++){const r=cs(s,cc);slS[sl*16+s]=(gP(r.ep,12,8,4)/24)|0;slF[sl*16+s]=gO(r.eo,11,2);}}
  for(let fl=0;fl<2048;fl++){const cc=idC();sO(cc.eo,11,2,fl);for(let s=0;s<16;s++)flS[fl*16+s]=gO(cs(s,cc).eo,11,2)^slF[s];}
  for(let sl=0;sl<495;sl++)for(let fl=0;fl<2048;fl++){
    const idx=fl*495+sl;if(fs2c[idx]!==-1)continue;
    const cid=nCl++;c2fs[cid]=idx;let mk=0;
    for(let s=0;s<16;s++){const ni=(flS[fl*16+s]^slF[sl*16+s])*495+slS[sl*16+s];if(ni===idx)mk|=1<<s;if(fs2c[ni]===-1)fs2c[ni]=(cid<<4)|s;}
    cSf[cid]=mk;
  }
}
const cMov=i32(nCl*18);
for(let cid=0;cid<nCl;cid++){const fs=c2fs[cid],fl=(fs/495)|0,sl=fs%495;for(let m=0;m<18;m++)cMov[cid*18+m]=fs2c[fm[fl*18+m]*495+sm[sl*18+m]];}

const fst4=u8(((nCl*2187+7)>>>3)<<2).fill(0xaa);
{
  const fu=new Uint32Array(fst4.buffer,0,fst4.byteLength>>>2);fst4[0]=0xa0;let qh=0,qt=1;q[0]=0;
  const exp=(st,nd,ps)=>{
    const cid=(st/2187)|0,tw=st-cid*2187,co=cid*18,to=tw*18;
    for(let m=0;m<18;m++){
      const pk=cMov[co+m],nc=pk>>>4,nt=twS[tm[to+m]*16+ii[pk&15]],ns=nc*2187+nt,b=ns>>>1,sh=(ns&1)<<2;
      if(((fst4[b]>>>sh)&15)===10){
        fst4[b]=(fst4[b]&~(15<<sh))|(nd<<sh);if(ps)q[qt++]=ns;
        const mk=cSf[nc];if(mk!==1)for(let s=1;s<16;s++)if((mk>>s)&1){
          const s2=nc*2187+twS[nt*16+s],b2=s2>>>1,h2=(s2&1)<<2;
          if(((fst4[b2]>>>h2)&15)===10){fst4[b2]=(fst4[b2]&~(15<<h2))|(nd<<h2);if(ps)q[qt++]=s2;}
        }
      }
    }
  };
  for(let d=0;d<7;d++){const end=qt;while(qh<end)exp(q[qh++],d+1,true);}
  while(qh<qt)exp(q[qh++],8,false);
  for(let wi=0,nSt=nCl*2187;wi<fu.length;wi++){const w=fu[wi];if(w!==0xaaaaaaaa)for(let k=0;k<8;k++)if(((w>>>(k<<2))&15)===8&&(wi<<3)+k<nSt)exp((wi<<3)+k,9,false);}
}

const PHI=[1,2,0,4,5,3],PHI_I=[2,0,1,5,3,4],S_INV=inv(URF3),M1=i32(18),M2=i32(18);
for(let m=0;m<18;m++){const f=(m/3)|0,p=m%3;M1[m]=PHI[f]*3+p;M2[m]=PHI_I[f]*3+p;}
const ok1=(tw,fl,sl,rem)=>{
  if(fsp[fl*495+sl]>rem||tsp[tw*495+sl]>rem)return false;
  if(rem>0&&rem<=9){const pk=fs2c[fl*495+sl],st=(pk>>>4)*2187+twS[tw*16+ii[pk&15]];if(((fst4[st>>>1]>>>((st&1)<<2))&15)>rem)return false;}
  return true;
};
const mkSt=c0=>{
  const bases=[c0,cj(S_INV,c0,URF3),cj(URF3,c0,S_INV)],maps=[[0,1,2,3,4,5],PHI_I,PHI],oris=[];
  for(let i=0;i<3;i++)for(let r=0;r<2;r++){
    const cube=r?inv(bases[i]):bases[i],a1=cj(S_INV,cube,URF3),a2=cj(URF3,cube,S_INV);
    oris.push({cube,map:maps[i],rev:r===1,tw:gO(cube.co,7,3),fl:gO(cube.eo,11,2),ss:gP(cube.ep,12,8,4),cp:gP(cube.cp,8,0,8),
      tw1:gO(a1.co,7,3),fl1:gO(a1.eo,11,2),sl1:(gP(a1.ep,12,8,4)/24)|0,tw2:gO(a2.co,7,3),fl2:gO(a2.eo,11,2),sl2:(gP(a2.ep,12,8,4)/24)|0});
  }
  return{oris,bl:25,bm:[],nd1:0};
};

const tEp=u8(12),tEp2=u8(12),p1=i32(25),p2=i32(25);
function sr(st,maxD1,lim){
  const{oris}=st;let nd=0;
  const rec=(oi,d1,d2)=>{const o=oris[oi],seq=[],mm=m=>o.map[(m/3)|0]*3+(o.rev?2-m%3:m%3);for(let i=0;i<d1;i++)seq.push(mm(p1[i]));for(let i=0;i<d2;i++)seq.push(mm(p2[i]));if(o.rev)seq.reverse();st.bl=d1+d2;st.bm=seq;};
  function dfs2(oi,cp,ep,sp,dp,lf,d1,d2T){
    if(++nd>=lim)return false;
    if(dp===0){if(cp===0&&ep===0&&sp===0){rec(oi,d1,d2T);return true;}return false;}
    for(let k=0;k<10;k++){const m=P2[k],f=(m/3)|0;if(f===lf||f===lf-3)continue;const ncp=cm[cp*10+k],nep=em[ep*10+k],nsp=spm[sp*10+k];if(csp[ncp*24+nsp]<dp&&esp[nep*24+nsp]<dp){p2[d2T-dp]=m;if(dfs2(oi,ncp,nep,nsp,dp-1,f,d1,d2T)||nd>=lim)return nd<lim;}}
    return false;
  }
  function dfs1(oi,tw,fl,ss,cp,t1,f1,s1,t2,f2,s2,dp,lf,lm,d1){
    if(nd>=lim||d1>=st.bl||++nd>=lim)return;
    if(dp===0){
      if(d1>0&&IP2[lm]&&(cp!==0||ss!==0))return;
      const m2=st.bl-1-d1;if(csp[cp*24+ss]>m2)return;
      let aE=oris[oi].cube.ep,bE=tEp;for(let i=0;i<d1;i++){const mv=MV[p1[i]].ep;for(let j=0;j<12;j++)bE[j]=aE[mv[j]];const t=aE;aE=bE;bE=t===oris[oi].cube.ep?tEp2:t;}
      const ep=gP(aE,8,0,8);if(cp===0&&ep===0&&ss===0){rec(oi,d1,0);return;}
      if(d1===0||!IP2[lm]){const h2=Math.max(csp[cp*24+ss],esp[ep*24+ss]);for(let d2=h2;d2<=m2&&nd<lim;d2++)if(dfs2(oi,cp,ep,ss,d2,lf,d1,d2))break;}
      return;
    }
    const rt=st.bl-2-d1+dp;
    for(let m=0;m<18;m++){
      const f=(m/3)|0;if(f===lf||f===lf-3)continue;
      const nss=ssm[ss*18+m];if(dp===1&&IP2[m]&&nss!==0)continue;
      const nt=tm[tw*18+m],nf=fm[fl*18+m];if(!ok1(nt,nf,(nss/24)|0,dp-1))continue;
      const ncp=cm18[cp*18+m];if(dp===1&&csp[ncp*24+nss]>st.bl-1-d1)continue;
      const m1=M1[m],nt1=tm[t1*18+m1],nf1=fm[f1*18+m1],ns1=sm[s1*18+m1];
      if(rt<=9&&!ok1(nt1,nf1,ns1,rt))continue;
      const m2=M2[m],nt2=tm[t2*18+m2],nf2=fm[f2*18+m2],ns2=sm[s2*18+m2];
      if(rt<=9&&!ok1(nt2,nf2,ns2,rt))continue;
      p1[d1-dp]=m;dfs1(oi,nt,nf,nss,ncp,nt1,nf1,ns1,nt2,nf2,ns2,dp-1,f,m,d1);
      if(nd>=lim||d1>=st.bl)return;
    }
  }
  while(st.nd1<=maxD1&&st.nd1<st.bl&&nd<lim){const d1=st.nd1;for(let o=0;o<6&&d1<st.bl&&nd<lim;o++){const s=oris[o];if(ok1(s.tw,s.fl,(s.ss/24)|0,d1))dfs1(o,s.tw,s.fl,s.ss,s.cp,s.tw1,s.fl1,s.sl1,s.tw2,s.fl2,s.sl2,d1,-1,-1,d1);}if(nd<lim)st.nd1++;}
  return nd;
}

const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',ids=rdd(I).sort();
const sts=ids.map(id=>mkSt(parse(rf(join(I,id,'cube.txt'),'utf8').trim())));
const cap=Math.max(2e6,sts.length*125e4);let used=0;
const run=(minL,maxD,l)=>{for(const st of sts)if(used<cap&&st.bl>=minL&&st.nd1<=maxD)used+=sr(st,maxD,Math.min(l,cap-used));};
run(0,11,1e6);run(17,12,12e5);run(18,13,35e5);
for(const i of sts.map((_,i)=>i).sort((a,b)=>sts[b].bl-sts[a].bl))if(used<cap&&sts[i].bl>=18&&sts[i].nd1<=14)used+=sr(sts[i],14,Math.min(5e6,cap-used));
for(const st of sts)if(st.bl>=25)sr(st,16,15e5);
for(let i=0;i<ids.length;i++){mkd(join(O,ids[i]),{recursive:true});wf(join(O,ids[i],'solution.txt'),sts[i].bm.map(m=>F[(m/3)|0]+['','2',"'"][m%3]).join(' ')+'\n');}
