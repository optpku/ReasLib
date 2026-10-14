"use strict";
const data = window.EXPERIMENT;
const summary = data.summary;
const labels = {keep_source:"保留教材声明",keep_item_local:"保留局部辅助声明",reuse_existing:"复用现有库",promote:"提升到 ReasLib",remove:"移除冗余"};
const format = new Intl.NumberFormat("zh-CN");
const money = value => `$${value.toFixed(2)}`;
const byId = new Map(data.items.map(item => [item.id,item]));
const bookNames = new Map(summary.books.map(book => [book.id,book.name]));
const buttons = new Map();
const counts = new Map();
const slider = document.querySelector("#timeline");
const minimum = data.events[0][0];
const maximum = data.events.at(-1)[0];
slider.min = minimum; slider.max = maximum; slider.step = 1; slider.value = maximum;
let timer = null;
function element(tag,text,css) {
  const node = document.createElement(tag);
  if(text !== undefined) node.textContent = text;
  if(css) node.className = css;
  return node;
}
function showItem(item) {
  const panel = document.querySelector("#item-detail");
  panel.replaceChildren(element("h3",`${bookNames.get(item.book)} · 最终通过`),element("p",item.original_declaration),element("pre",item.statement));
  panel.append(element("p",`最终处理：${item.actions.map(action => labels[action] || action).join("、")}；该条目已记录估算费用 ${money(item.usage.estimated_usd || 0)}。`));
  const link = element("a","查看当前 Lean 源码 ↗");
  link.href = `../../${item.source}`; panel.append(link);
  const names = item.declarations.filter(entry => entry.final_name && entry.final_name !== entry.source_name);
  for(const entry of names) panel.append(element("p",`当前名称：${entry.final_name}`));
}
for(const book of summary.books) {
  const card = element("article",undefined,"book-card");
  const count = element("p","", "book-count"); counts.set(book.id,count);
  card.append(element("h3",book.name),count);
  const dots = element("div",undefined,"dots");
  for(const item of data.items.filter(item => item.book === book.id)) {
    const dot = element("button",undefined,"dot success"); dot.type = "button";
    dot.title = item.original_declaration; dot.setAttribute("aria-label",`${book.name}：${item.original_declaration}`);
    dot.addEventListener("click",() => showItem(item));
    buttons.set(item.id,dot); dots.append(dot);
  }
  card.append(dots); document.querySelector("#book-grids").append(card);
}
function renderTime() {
  const time = Number(slider.value); const states = new Map();
  for(const [at,id,status] of data.events) {if(at > time) break; states.set(id,status);}
  const total = {success:0,started:0,failed:0,pending:0};
  const books = new Map(summary.books.map(book => [book.id,0]));
  for(const [id,button] of buttons) {
    let state = states.get(id) || "pending";
    if(state === "resumed_success") state = "success";
    if(!(state in total)) state = "pending";
    total[state]++; button.className = `dot ${state}`;
    if(state === "success") {const book = byId.get(id).book; books.set(book,books.get(book)+1);}
  }
  for(const [book,count] of counts) count.textContent = `${books.get(book)} / 100 项在此时已有成功记录`;
  document.querySelector("#time-label").textContent = new Date(time*1000).toLocaleString("zh-CN",{timeZone:"Asia/Shanghai",hour12:false})+" 北京时间";
  document.querySelector("#frame-stats").textContent = `成功记录 ${total.success} · 处理中 ${total.started} · 失败 ${total.failed} · 未开始 ${total.pending}`;
}
function stop() {clearInterval(timer);timer=null;document.querySelector("#play").textContent="播放过程";}
document.querySelector("#play").addEventListener("click",() => {
  if(timer) {stop();return;}
  if(Number(slider.value)>=maximum) slider.value=minimum;
  document.querySelector("#play").textContent="暂停";
  timer=setInterval(() => {slider.value=Math.min(maximum,Number(slider.value)+(maximum-minimum)/180);renderTime();if(Number(slider.value)>=maximum)stop();},100);
});
slider.addEventListener("input",() => {stop();renderTime();});
document.querySelector("#latest").addEventListener("click",() => {stop();slider.value=maximum;renderTime();});
renderTime();
for(const book of summary.books) {
  const label = element("div",undefined,"bar-label");label.append(element("span",book.name),element("strong",money(book.usage.estimated_usd)));
  const track=element("div",undefined,"bar-track");const fill=element("div",undefined,"bar-fill");fill.style.width=`${book.usage.estimated_usd/60*100}%`;track.append(fill);
  document.querySelector("#cost-bars").append(label,track);
}
const usage=summary.billing.batch300.usage;
for(const [name,key] of [["输入 token","input_tokens"],["其中缓存输入","cached_input_tokens"],["输出 token","output_tokens"],["其中推理输出","reasoning_output_tokens"]]) {
  const row=element("div");row.append(element("dt",name),element("dd",format.format(usage[key])));document.querySelector("#tokens").append(row);
}
for(const [action,count] of Object.entries(summary.item_action_counts)) document.querySelector("#actions").append(element("span",`${labels[action] || action} · ${count} 项`));
function renderTable() {
  const query=document.querySelector("#search").value.toLowerCase();
  const items=data.items.filter(item=>`${item.original_declaration} ${item.source} ${bookNames.get(item.book)}`.toLowerCase().includes(query));
  const table=document.querySelector("#item-table");table.replaceChildren();
  for(const item of items.slice(0,30)) {
    const row=element("tr");row.append(element("td",bookNames.get(item.book).split(" · ")[0]),element("td",item.original_declaration),element("td",item.actions.map(action=>labels[action]||action).join("、")));
    const cell=element("td");const link=element("a","Lean ↗");link.href=`../../${item.source}`;cell.append(link);row.append(cell);table.append(row);
  }
  document.querySelector("#search-count").textContent=`找到 ${items.length} 项，显示前 ${Math.min(30,items.length)} 项。完整索引见 items.json。`;
}
document.querySelector("#search").addEventListener("input",renderTable);renderTable();
