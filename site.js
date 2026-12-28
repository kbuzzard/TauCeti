(() => {
  'use strict';
  const $ = (sel, obj = document) => obj.querySelector(sel);
  const $$ = (sel, obj = document) => Array.from(obj.querySelectorAll(sel));
  const tbody = $('#changes tbody');
  if (!tbody) return;
  const query = $('#query'), rows = $$('tr', tbody);
  const tabs = $$('.filters button'), views = tabs.map(b => b.dataset.view);
  const headlines = $$('#changes th'), pager = $('.pagination');
  const table = $('#changes'), tracker = $('#tracker');
  const intro = $('#view-intro');
  const firstIntro = intro.textContent;
  const pagesize = 8;
  const fold = str => str.normalize('NFKD').toLowerCase().replace(/\p{M}/gu,'')
    .replace(/[−–—-]/g,' ').replace(/\s+/g,' ').trim();
  const index = rows.map(row => fold(row.dataset.search+' '+row.textContent));
  const isOpen = state => !['draft','merged'].includes(state);
  let view = 'open', page = 0;
  function render() {
    const words = fold(query.value).split(' ').filter(Boolean);
    let matched = [];
    rows.forEach((row,i) => {
      const state = row.dataset.state;
      const matchesView = view === 'all' || (view === 'open' ? isOpen(state) : state === view);
      if (matchesView && words.every(w => index[i].includes(w))) matched.push(row);
      row.hidden = true;
    });
    page = Math.max(0, Math.min(page, Math.ceil(matched.length/pagesize)-1));
    const start = page*pagesize, end = Math.min(start+pagesize,matched.length);
    for(const row of matched.slice(start,end)) row.hidden=false;
    tabs.forEach(b=>b.setAttribute('aria-pressed', String(b.dataset.view===view)));
    const text = matched.length ? (start+1)+'–'+end+' of '+matched.length : 'No matches';
    $('#range').textContent = text;
    $('#totals').textContent = text + (view === 'all'?' across all changes':' in '+view);
    $('#prev').disabled = page===0;
    $('#next').disabled = end>=matched.length;
    $('#clear').hidden = view==='open' && !query.value && !page;
    table.hidden = matched.length===0;
    $('.empty').hidden = matched.length>0;
    pager.hidden = matched.length===0;
    const drafted = view==='draft', mixed = view==='all';
    table.classList.toggle('main-drafts',drafted);
    headlines[0].textContent = drafted ? 'Section' : mixed ? 'PR or §' : 'PR';
    headlines[1].textContent = drafted ? 'Draft and source' : 'Change';
    headlines[3].textContent = drafted ? 'Waiting on' : mixed ? 'Details' : view==='merged' ? 'On main' : 'Used by';
    intro.textContent = ({
      all:'Searching all PRs and drafts. Choose a tab to narrow these results.',
      review:'CI passed at the last check. A reviewer’s worker checks claims and eligibility again.',
      staging:'The merge queue is testing these changes together. They count as open until they land.',
      draft:'These files are already written. Select a title to read its source, or a dependency to follow it.',
      merged:'Each change has a verified commit on Tau Ceti main. Select its hash to inspect the merge.'
    })[view] || firstIntro;
  }
  function stateFromURL(){
    const p=new URLSearchParams(location.search);
    query.value = (p.get('q')||'').slice(0,256);
    view=views.includes(p.get('view')) ? p.get('view') : query.value ? 'all':'open';
    page=Number(p.get('page'))||0;
    if(!Number.isSafeInteger(page)) page=0;
    render();
  }
  function update(mode='replace', scroll=false) {
    render();
    const url=new URL(location.href);
    url.search='';
    if(view!=='all'&&(view!=='open'||query.value)) url.searchParams.set('view',view);
    if(query.value) url.searchParams.set('q',query.value);
    if(page) url.searchParams.set('page',String(page));
    url.hash='tracker';
    if(location.protocol==='http:'||location.protocol==='https:') {
      if (mode==='push') history.pushState(null,'',url); else history.replaceState(null,'',url);
    }
    if(scroll) tracker.scrollIntoView({block:'start'});
  }
  function select(v, clear=false, scroll=false) {
    view=v;
    if(clear) query.value='';
    page=0;
    update('push',scroll);
  }
  query.addEventListener('input',()=>{
    page=0;
    view=query.value.trim() ? 'all' : 'open';
    update();
  });
  $$('.reset, #clear').forEach(b=>b.addEventListener('click',()=>select('open',true)));
  tabs.forEach(b=>b.addEventListener('click',()=>select(b.dataset.view)));
  $$('.stat').forEach(a=>a.addEventListener('click',ev=>{
    if(ev.button||ev.ctrlKey||ev.metaKey||ev.altKey||ev.shiftKey) return;
    ev.preventDefault();select(a.dataset.view,true,true);
  }));
  $$('[data-find]').forEach(a=>a.addEventListener('click',ev=>{
    if(ev.button||ev.ctrlKey||ev.metaKey||ev.altKey||ev.shiftKey) return;
    ev.preventDefault();
    query.value=a.dataset.find;
    select('draft',false,true);
  }));
  $('#prev').addEventListener('click',()=>{page--;update('push',true);});
  $('#next').addEventListener('click',()=>{page++;update('push',true);});
  window.addEventListener('popstate',stateFromURL);
  document.addEventListener('keydown',ev=>{
    if(ev.key==='Escape' && document.activeElement===query) {
      ev.preventDefault();
      select('open',true);
    }
  });
  const onHash=()=>{
    if(location.hash==='#run') $('#run').open=true;
    if(location.hash.startsWith('#draft-')) {
      const name=location.hash.slice(7);
      if(document.getElementById('draft-'+name)) {
        query.value=name;
        select('draft',false,true);
      }
    }
  };
  window.addEventListener('hashchange',onHash);
  $$('[data-copy]').forEach(b=>b.addEventListener('click',async()=>{
    const source=document.getElementById(b.dataset.copy);
    let msg='Copied';
    try {
      await navigator.clipboard.writeText(source.textContent);
    } catch {
      const range=document.createRange();
      range.selectNodeContents(source);
      const selection=window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      msg='Selected';
    }
    $('span',b).textContent=msg;
    $('#copied').textContent=msg==='Copied' ? 'Copied to clipboard' : 'Text selected. Use the copy shortcut.';
    clearTimeout(b.timer);
    b.timer=setTimeout(()=>{$('span',b).textContent='Copy';},2000);
  }));
  stateFromURL();
  document.documentElement.classList.add('enhanced');
  onHash();
})();
