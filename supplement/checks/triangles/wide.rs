//! Insert exact comparisons of the deployed binary tapes into the
//! dynamic all-low triangle replay, without rerunning any discovery.
fn main() {
    let root = std::path::Path::new("supplement").canonicalize().unwrap();
    let text = include_str!("../../lib/triangles/check.rs")
        .replace("#[path = \"../../", &format!("#[path = \"{}/", root.display()));
    let anchor = "let old = ledger::evaluate(dir, &a.rows, &raw, 12);";
    assert_eq!(text.matches(anchor).count(), 1);
    let extra = r#"
 let tape=std::env::args().nth(2).unwrap();
 let cmp = |key:&str,chunk:usize|{
   let f=std::fs::read(format!("{tape}/{key}")).unwrap();
   assert_eq!(f.len(),chunk*(raw.len()+usize::from(key=="wide.edges")));
   f
 };
 {
 let e=cmp("wide.edges",12);
 for (i, row) in e.chunks_exact(12).enumerate() {
    let expected=if i==0{[104290,654907,28997079]}else{raw[i-1]};
    for (x,y) in expected.iter().zip(row.chunks_exact(4)){assert_eq!(&x.to_le_bytes(),y);}
 }
 }
 {
 let h=cmp("wide.sides",16);
 let r=cmp("wide.grants",8);
 for (i,&[x,y,z]) in old.iter().enumerate(){
    assert_eq!(&x.to_le_bytes(),&h[16*i..16*i+8]);
    assert_eq!(&y.to_le_bytes(),&h[16*i+8..16*i+16]);
    assert_eq!(&z.to_le_bytes(),&r[8*i..8*i+8]);
 }
 }
 "#;
    println!("{}", text.replace(anchor, &format!("{anchor}\n{extra}")));
}
