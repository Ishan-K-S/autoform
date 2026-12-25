(()=>{
const $=(s,r=document)=>r.querySelector(s),$$=(s,r=document)=>[...r.querySelectorAll(s)];
// current page in nav
const slug=document.body.dataset.slug;
const cur=$(`.side a[data-slug="${slug}"]`);if(cur){cur.classList.add('cur');cur.scrollIntoView({block:'center'})}
// theme + menu
$('#theme').onclick=()=>{const r=document.documentElement;const d=getComputedStyle(r).getPropertyValue('--bg').trim()==='#14161a';const n=d?'light':'dark';r.dataset.theme=n;try{localStorage.setItem('theme',n)}catch(e){}};
const setMenu=o=>{$('#side').classList.toggle('open',o);document.documentElement.classList.toggle('menu-open',o);$('#menu').setAttribute('aria-expanded',o)};
$('#menu').onclick=()=>setMenu(!$('#side').classList.contains('open'));
// a menu left open would keep the page locked once the screen is wide enough to hide the button
addEventListener('resize',()=>{if(getComputedStyle($('#menu')).display==='none')setMenu(false)});
// lightbox
const lb=$('#lightbox');const fit=$('.lbfit',lb);const setSize=a=>{lb.classList.toggle('actual',a);fit.textContent=a?'Fit to window':'Actual size'};
document.addEventListener('click',e=>{const z=e.target.closest('.zoom');if(z){$('img',lb).src=$('img',z).src;setSize(false);lb.hidden=false;return}if(lb.hidden)return;if(e.target.closest('.lbfit')||e.target.matches('#lightbox img')){setSize(!lb.classList.contains('actual'));return}if(e.target.closest('.lbclose')||e.target===lb||e.target.matches('.lbscroll,.lbbar'))lb.hidden=true});
// copy buttons
$$('pre').forEach(pre=>{const b=document.createElement('button');b.className='copy';b.textContent='Copy';b.onclick=()=>{navigator.clipboard.writeText(($('code',pre)||pre).textContent).then(()=>{b.textContent='Copied';setTimeout(()=>b.textContent='Copy',1400)})};pre.appendChild(b)});
// toc highlight
const links=$$('.toc a');const map=new Map(links.map(a=>[a.hash.slice(1),a]));
if('IntersectionObserver'in window&&links.length){const io=new IntersectionObserver(es=>{es.forEach(en=>{if(en.isIntersecting){links.forEach(l=>l.classList.remove('on'));const a=map.get(en.target.id);a&&a.classList.add('on')}})},{rootMargin:'-70px 0px -75% 0px'});$$('h2[id],h3[id]').forEach(h=>io.observe(h))}
// table filters
$$('.tfilter').forEach(inp=>{const wrap=inp.nextElementSibling;if(!wrap)return;const tbs=$$('tbody',wrap.matches('.tablewrap')?wrap:wrap.parentNode);inp.addEventListener('input',()=>{const q=inp.value.toLowerCase();let sib=inp.nextElementSibling;const tbl=sib&&$('table',sib);if(!tbl)return;$$('tbody tr',tbl).forEach(r=>r.hidden=q&&!r.textContent.toLowerCase().includes(q))})});
// module-page filter spans several tables
const mf=$('.tfilter');if(mf&&slug==='modules'){mf.addEventListener('input',()=>{const q=mf.value.toLowerCase();$$('table.modules tbody tr').forEach(r=>r.hidden=q&&!r.textContent.toLowerCase().includes(q));$$('table.modules').forEach(t=>{const any=$$('tbody tr',t).some(r=>!r.hidden);t.closest('.tablewrap').hidden=!any;const h=t.closest('.tablewrap').previousElementSibling;if(h&&h.tagName==='H3')h.hidden=!any})})}
// gallery
const gf=$('.gfilter');if(gf){let tag='';const apply=()=>{const q=gf.value.toLowerCase();$$('.card.fig,.galfig').forEach(c=>{const ok=(!tag||(c.dataset.tags||'').split(' ').includes(tag))&&(!q||(c.dataset.text||'').includes(q));c.hidden=!ok})};gf.oninput=apply;$$('.chip').forEach(b=>b.onclick=()=>{tag=b.dataset.tag;$$('.chip').forEach(x=>x.classList.toggle('on',x===b));apply()})}
// stage explorer
$$('.explorer').forEach(ex=>{const btns=$$('li button',ex),det=$('.detail',ex);const show=b=>{btns.forEach(x=>x.classList.toggle('on',x===b));det.innerHTML=$('template',b.parentNode).innerHTML};btns.forEach(b=>b.onclick=()=>show(b));show(btns[0])});
// search
let idx=null;const q=$('#q'),res=$('#results');let sel=-1;
const load=()=>idx||(idx=fetch('assets/search-index.json').then(r=>r.json()).catch(()=>[]));
const esc=s=>s.replace(/[&<>]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;'}[c]));
const rx=(w,f)=>new RegExp('(?<![\\w])('+w.replace(/[.*+?^${}()|[\]\\]/g,'\\$&')+')',f);
const hi=(t,ws)=>{let o=esc(t);ws.forEach(w=>{o=o.replace(rx(w,'ig'),'<mark>$1</mark>')});return o};
async function run(){const v=q.value.trim().toLowerCase();if(!v){res.style.display='none';return}const ws=v.split(/\s+/);const data=await load();const out=[];
data.forEach(p=>{let s=0;const ti=p.title.toLowerCase();ws.forEach(w=>{if(rx(w,'i').test(ti))s+=10;if(rx(w,'i').test(p.summary))s+=3;const c=(p.text.match(rx(w,'gi'))||[]).length;s+=Math.min(c,5)});
if(ws.every(w=>rx(w,'i').test(ti+' '+p.summary+' '+p.text))){out.push({s,p,a:'',t:p.title,x:p.summary});p.heads.forEach(h=>{if(ws.every(w=>rx(w,'i').test(h.t)))out.push({s:s+6,p,a:'#'+h.a,t:p.title+' › '+h.t,x:''})})}
});
out.sort((a,b)=>b.s-a.s);const top=out.slice(0,9);
res.innerHTML=top.length?top.map(r=>{let sn=r.x;if(!sn){const t=r.p.text,m=rx(ws[0],'i').exec(t);if(m){let a=Math.max(0,m.index-50),b=Math.min(t.length,m.index+110);if(a>0)a=t.indexOf(' ',a)+1;if(b<t.length){const e=t.lastIndexOf(' ',b);if(e>m.index)b=e}sn=(a>0?'…':'')+t.slice(a,b)+(b<t.length?'…':'')}}return `<a href="${r.p.slug}.html${r.a}"><b>${hi(r.t,ws)}</b><small>${hi(sn,ws)}</small></a>`}).join(''):'<a><small>No matches</small></a>';
res.style.display='block';sel=-1}
q.addEventListener('input',run);q.addEventListener('focus',()=>{load();if(q.value)run()});
document.addEventListener('click',e=>{if(!e.target.closest('.search'))res.style.display='none'});
q.addEventListener('keydown',e=>{const as=$$('a[href]',res);if(e.key==='ArrowDown'||e.key==='ArrowUp'){e.preventDefault();sel=(sel+(e.key==='ArrowDown'?1:-1)+as.length)%as.length;as.forEach((a,i)=>a.classList.toggle('sel',i===sel))}else if(e.key==='Enter'&&as.length){location.href=as[Math.max(sel,0)].href}else if(e.key==='Escape'){res.style.display='none';q.blur()}});
document.addEventListener('keydown',e=>{if(e.key==='/'&&!/INPUT|TEXTAREA/.test(document.activeElement.tagName)){e.preventDefault();q.focus()}if(e.key==='Escape'){lb.hidden=true;setMenu(false)}});
// glossary: offer a way back to the page the reader came from
if(document.body.dataset.slug==='glossary'&&document.referrer){const u=new URL(document.referrer);if(u.origin===location.origin&&!u.pathname.endsWith('/glossary.html')){const a=document.createElement('a');a.className='back';a.href=document.referrer;a.textContent='← Back to the page you were reading';a.onclick=e=>{if(history.length>1){e.preventDefault();history.back()}};a.textContent='← Back';const t=location.hash&&document.getElementById(decodeURIComponent(location.hash.slice(1))),row=t&&t.closest('tr');if(row){row.lastElementChild.append(' ',a)}else{a.textContent='← Back to the page you were reading';const h=$('article .lede');h&&h.after(a)}}}
})();
