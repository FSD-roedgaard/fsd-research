const filter = document.querySelector('#filter')
const q = document.querySelector('#q')
const groups = document.querySelectorAll('.group')
function updateList(){
  let n = 0
  const words = q.value.toLowerCase().trim().split(/\s+/)
  for(const g of groups){
    let m = 0
    const sub = g.querySelector('h3').firstChild.textContent
    for(const row of g.querySelectorAll('li')){
      const source = (sub+' '+row.querySelector('a').textContent).toLowerCase()
      row.hidden = !words.every(w=>source.includes(w))
      if(!row.hidden) m++
    }
    g.hidden = !m
    g.querySelector('small').textContent = m
    n += m
  }
  document.querySelector('#count').textContent = n === 1 ? '1 work' : n + ' works'
}
filter.hidden = false
q.addEventListener('input',updateList)
for(const link of document.querySelectorAll('.subjects a')) link.addEventListener('click',()=>{q.value='';updateList()})
updateList()
