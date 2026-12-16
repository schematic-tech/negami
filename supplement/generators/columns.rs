//! Lossless column storage for the integer price tables. Pack and unpack
//! use the same row grammar. All arithmetic on prices is checked i128.
use std::io::{self, Read, Write};

#[derive(Clone, Copy)]
enum Table {
    Low,
    Values,
    Pairs,
    Plain,
}

impl Table {
    fn transform(self, col: usize, value: i128, prev: i128, pack: bool) -> i128 {
        match (self, col) {
            // Turn, contact and level numbers usually advance by one.
            (Self::Low | Self::Values | Self::Pairs, 0) => {
                if pack {
                    value - prev
                } else {
                    value + prev
                }
            }
            // Signed closed price numerators usually lie on the D1/40 grid.
            // The odd codes preserve every numerator outside that grid.
            (Self::Low, 1) => {
                const UNIT: i128 = 6237 * 40;
                if pack {
                    if value % UNIT == 0 {
                        2 * (value / UNIT)
                    } else {
                        2 * value + 1
                    }
                } else if value % 2 == 0 {
                    value / 2 * UNIT
                } else {
                    (value - 1) / 2
                }
            }
            (Self::Values, 1) => {
                if pack {
                    assert_eq!(value % 40, 0);
                    value / 40
                } else {
                    value * 40
                }
            }
            _ => value,
        }
    }
}
fn write_number(dest: &mut Vec<u8>, n: i128) {
    let mut x = ((n << 1) ^ (n >> 127)) as u128;
    while x >= 128 {
        dest.push((x as u8) | 128);
        x >>= 7;
    }
    dest.push(x as u8);
}
fn number(data: &mut &[u8]) -> i128 {
    let mut x = 0u128;
    for shift in (0..128).step_by(7) {
        let (&b, rest) = data.split_first().unwrap();
        *data = rest;
        if shift == 126 {
            assert!(b < 4);
        }
        x |= u128::from(b & 127) << shift;
        if b < 128 {
            return ((x >> 1) as i128) ^ -((x & 1) as i128);
        }
    }
    panic!("invalid variable-length integer")
}

fn pack(table: Table, data: &[u8], out: &mut impl Write) {
    let mut columns = vec![Vec::new()];
    let mut prev = 0;
    let (mut i, mut col) = (0, 0);
    while i < data.len() {
        let ch = data[i];
        if ch.is_ascii_digit() || ch == b'-' {
            columns[0].push(0);
            if ch == b'-' {
                i += 1;
            }
            let start = i;
            let mut value = 0i128;
            while i < data.len() && data[i].is_ascii_digit() {
                value = 10 * value + i128::from(data[i] - b'0');
                i += 1;
            }
            assert!(i > start && (data[start] != b'0' || (i == start + 1 && ch != b'-')));
            if ch == b'-' {
                value = -value;
            }
            if columns.len() == col + 1 {
                columns.push(Vec::new());
            }
            write_number(
                &mut columns[col + 1],
                table.transform(col, value, prev, true),
            );
            if col == 0 {
                prev = value;
            }
            col += 1;
        } else {
            assert!(ch == b' ' || ch == b'\n' || ch.is_ascii_alphabetic());
            columns[0].push(ch);
            i += 1;
            if ch == b'\n' {
                col = 0;
            }
        }
    }
    out.write_all(b"NPC1").unwrap();
    out.write_all(&u32::try_from(columns.len()).unwrap().to_le_bytes())
        .unwrap();
    for c in columns {
        out.write_all(&u32::try_from(c.len()).unwrap().to_le_bytes())
            .unwrap();
        out.write_all(&c).unwrap();
    }
}
fn length(data: &mut &[u8]) -> usize {
    let (head, rest) = data.split_at(4);
    *data = rest;
    u32::from_le_bytes(head.try_into().unwrap()) as usize
}
fn unpack(table: Table, mut data: &[u8], out: &mut impl Write) {
    data = data.strip_prefix(b"NPC1").unwrap();
    let n = length(&mut data);
    assert!((2..=64).contains(&n));
    let mut columns = Vec::new();
    for _ in 0..n {
        let count = length(&mut data);
        let (c, rest) = data.split_at(count);
        columns.push(c);
        data = rest;
    }
    assert!(data.is_empty());
    let mut prev = 0;
    let mut col = 0;
    let (template, values) = columns.split_first_mut().unwrap();
    for &ch in template.iter() {
        if ch == 0 {
            let v = table.transform(col, number(&mut values[col]), prev, false);
            write!(out, "{v}").unwrap();
            if col == 0 {
                prev = v;
            }
            col += 1;
        } else {
            out.write_all(&[ch]).unwrap();
            if ch == b'\n' {
                col = 0;
            }
        }
    }
    assert!(values.iter().all(|s| s.is_empty()));
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let table = match args[2].as_str() {
        "low" => Table::Low,
        "values" => Table::Values,
        "pairs" => Table::Pairs,
        "fees" | "turns" | "steps" | "joins" => Table::Plain,
        _ => panic!("unknown price table"),
    };
    let mut data = vec![];
    io::stdin().read_to_end(&mut data).unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    match args[1].as_str() {
        "pack" => pack(table, &data, &mut out),
        "unpack" => unpack(table, &data, &mut out),
        _ => panic!("use pack or unpack"),
    }
    out.flush().unwrap();
}
