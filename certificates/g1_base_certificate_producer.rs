// Exact, fixed finite induction base. No external crates or floating point.
use std::{collections::BTreeSet,fs::File,io::{BufWriter,Write}};
const LO:u64=256;
const HI:u64=55296;
const INF:u32=1000000;
fn board(t:u64)->Vec<usize>{
    let mut out=Vec::new(); let mut v=1;
    while v<=t {let mut x=v;let mut n=0;while x<=t {n+=1;x*=2;}out.push(n);v*=3;}out
}
fn requirement(mask:usize,h:usize,hn:usize)->usize{
    let mut r=0;for b in 0..h.saturating_sub(1){
        if b<hn && mask&(3<<b)==0 {r|=1<<b;}
    }r
}
fn main(){
    let path=std::env::args().nth(1).expect("certificate output path");
    let mut thresholds=BTreeSet::new();let mut a=1u64;
    while a<=HI {let mut b=a;while b<=HI{if b>=LO{thresholds.insert(b);}b*=3;}a*=2;}
    let mut w=BufWriter::new(File::create(path).unwrap());
    writeln!(w,"G1_BASE_V1 {LO} {HI} {}",thresholds.len()).unwrap();
    let mut states=0usize;
    for t in thresholds {
        let rows=board(t);
        let hs:Vec<usize>=(0..rows[0]).map(|a|rows.iter().filter(|&&l|l>a).count()).collect();
        let mut table:Vec<Vec<u32>>=vec![(0usize..1<<hs[0]).map(|s|s.count_ones()).collect()];
        for a in 0..hs.len()-1{
            let hn=hs[a+1];let mut next=vec![INF;1<<hn];
            for (s,&v) in table[a].iter().enumerate(){
                let r=requirement(s,hs[a],hn);next[r]=next[r].min(v);
            }
            for b in 0..hn{for s in 0usize..1<<hn{if s&(1<<b)!=0{next[s]=next[s].min(next[s^(1<<b)]);}}}
            for (s,v) in next.iter_mut().enumerate(){assert!(*v<INF);*v+=s.count_ones();}
            table.push(next);
        }
        let (mut s,&opt)=table.last().unwrap().iter().enumerate().min_by_key(|x|x.1).unwrap();
        let mut cover=vec![0usize;hs.len()];cover[hs.len()-1]=s;
        for a in (0..hs.len()-1).rev(){
            let need=table[a+1][s]-s.count_ones();
            let previous=(0..1<<hs[a]).find(|&v|table[a][v]==need && requirement(v,hs[a],hs[a+1])&!s==0).unwrap();
            cover[a]=previous;s=previous;
        }
        writeln!(w,"BOARD {t} {} {opt}",hs.len()).unwrap();
        for (a,values) in table.iter().enumerate(){
            states+=values.len();write!(w,"P {a} {}",values.len()).unwrap();
            for v in values{write!(w," {v}").unwrap();}writeln!(w).unwrap();
        }
        write!(w,"COVER").unwrap();for s in cover{write!(w," {s}").unwrap();}writeln!(w).unwrap();
        println!("PRODUCED t={t} cells={} tau={opt}",rows.iter().sum::<usize>());
    }
    writeln!(w,"END").unwrap();w.flush().unwrap();
    println!("PRODUCER_DONE all_finite_base_states={states}; independent checker still required");
}
