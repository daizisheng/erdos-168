// Separate certificate verifier: no optimizer and no producer code import.
// Lower bound by potentials on ALL legal original column transitions.
use std::{fs,collections::BTreeMap};
fn token<'a>(it:&mut impl Iterator<Item=&'a str>,s:&str){assert_eq!(it.next(),Some(s));}
fn number<'a>(it:&mut impl Iterator<Item=&'a str>)->usize{it.next().unwrap().parse().unwrap()}
fn main(){
    let file=fs::read_to_string(std::env::args().nth(1).expect("certificate path")).unwrap();
    let mut it=file.split_whitespace();token(&mut it,"G1_BASE_V1");
    assert_eq!(number(&mut it),256);assert_eq!(number(&mut it),55296);
    let declared=number(&mut it);
    let wanted:Vec<usize>=(256..=55296).filter(|&t|{
        let mut u=t;while u%2==0{u/=2;}while u%3==0{u/=3;}u==1
    }).collect();assert_eq!(wanted.len(),declared);
    let mut transition_count=0u64;let mut corner_count=0usize;let mut total_states=0usize;
    for &t in &wanted{
        token(&mut it,"BOARD");assert_eq!(number(&mut it),t);
        let width=number(&mut it);let claimed=number(&mut it);
        // Independent reconstruction by factoring each integer <=t.
        let mut points=BTreeMap::new();let mut counts=[0usize;3];
        for value in 1..=t{
            let mut u=value;let(mut a,mut b)=(0,0);
            while u%2==0{u/=2;a+=1;}while u%3==0{u/=3;b+=1;}
            if u==1{points.insert((a,b),false);counts[(a+3*(b+1)-b)%3]+=1;}
        }
        let real_width=points.keys().map(|x|x.0).max().unwrap()+1;assert_eq!(width,real_width);
        let heights:Vec<usize>=(0..width).map(|a|points.keys().filter(|p|p.0==a).count()).collect();
        for a in 0..width{for b in 0..heights[a]{assert!(points.contains_key(&(a,b)));}}
        let lens:Vec<usize>=(0..4).map(|b|points.keys().filter(|p|p.1==b).count()).collect();
        let mut corrected=counts;
        if lens[0]-lens[1]==2{corrected[(lens[0]-1)%3]-=1;}
        else if (lens[0]-lens[1],lens[1]-lens[2],lens[2]-lens[3])==(1,2,2){corrected[lens[0]%3]-=1;}
        let g=*corrected.iter().min().unwrap();assert_eq!(claimed,g,"claimed target at {t}");
        let mut potentials=Vec::new();
        for a in 0..width{
            token(&mut it,"P");assert_eq!(number(&mut it),a);
            let size=number(&mut it);assert_eq!(size,1<<heights[a]);
            let row:Vec<usize>=(0..size).map(|_|number(&mut it)).collect();
            assert!(row.iter().all(|&v|v<=points.len()));total_states+=size;potentials.push(row);
        }
        for s in 0usize..potentials[0].len(){assert!(potentials[0][s]<=s.count_ones() as usize);}
        for a in 0..width-1{
            // Legal iff every actual corner based in column a is hit.
            let ys:Vec<usize>=(0..heights[a]).filter(|&b|
                points.contains_key(&(a,b+1)) && points.contains_key(&(a+1,b))).collect();
            for left in 0usize..potentials[a].len(){
                let absent:Vec<usize>=ys.iter().copied().filter(|&b|
                    (left>>b)&1==0 && (left>>(b+1))&1==0).collect();
                for right in 0usize..potentials[a+1].len(){
                    if absent.iter().any(|&b|(right>>b)&1==0){continue;}
                    transition_count+=1;
                    assert!(potentials[a+1][right]<=potentials[a][left]+right.count_ones() as usize,
                        "invalid lower-bound potential at t={t},a={a},left={left},right={right}");
                }
            }
        }
        assert!(potentials.last().unwrap().iter().all(|&p|p>=g));
        token(&mut it,"COVER");let mut cost=0;
        for a in 0..width{
            let mask=number(&mut it);assert!(mask<1<<heights[a]);cost+=mask.count_ones() as usize;
            for b in 0..heights[a]{*points.get_mut(&(a,b)).unwrap()=(mask>>b)&1!=0;}
        }
        assert_eq!(cost,g);
        for (&(a,b),&chosen) in &points{
            if let (Some(&east),Some(&north))=(points.get(&(a+1,b)),points.get(&(a,b+1))){
                corner_count+=1;assert!(chosen||east||north,"uncovered original corner at {t},{a},{b}");
            }
        }
        println!("VERIFIED_BASE t={t} cells={} raw={counts:?} g={g} lower=all_transitions upper=actual_cover",points.len());
    }
    token(&mut it,"END");assert!(it.next().is_none());
    println!("CERTIFICATE_PASS thresholds={declared} states={total_states} legal_transitions={transition_count} original_corners={corner_count} real_scope=[256,55296]");
    println!("Finite exact certificate only; uniform paper and verifier correctness require mathematical review.");
}
