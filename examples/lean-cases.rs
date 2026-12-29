use std::{
    env,
    error::Error,
    fmt::Write as _,
    fs::File,
    io::{BufWriter, Write},
    iter,
};

use sungma_lang::{
    compiler::{bytes, compile},
    non_empty::NonEmpty,
    nonempty,
    rewrite::Rewrite::{self, Computed, Exclusion, FactTo, Intersection, This, Union},
};

const LARGE: u32 = 5_000;

type Failure = Box<dyn Error>;

struct Rng(u64);

impl Rng {
    fn draw(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn below(&mut self, bound: u32) -> u32 {
        u32::try_from(self.draw() % u64::from(bound.max(1))).unwrap_or_default()
    }

    fn id(&mut self) -> u32 {
        match self.below(4) {
            0 => self.below(10),
            1 => u32::MAX - self.below(2),
            _ => u32::try_from(self.draw() >> 32).unwrap_or_default(),
        }
    }

    fn leaf(&mut self) -> Rewrite<u32> {
        match self.below(3) {
            0 => This,
            1 => Computed(self.id()),
            _ => FactTo {
                factset: self.id(),
                computed: self.id(),
            },
        }
    }

    fn operator(&mut self, others: u32, depth: u32) -> Rewrite<u32> {
        let first = self.bushy(depth);
        let others = (0..others).map(|_| self.bushy(depth)).collect();
        let operands = NonEmpty::with_rest(first, others);
        match self.below(2) {
            0 => Union(operands),
            _ => Intersection(operands),
        }
    }

    fn bushy(&mut self, depth: u32) -> Rewrite<u32> {
        if depth == 0 || self.below(100) < 30 {
            return self.leaf();
        }
        if self.below(3) == 0 {
            return exclusion(self.bushy(depth - 1), self.bushy(depth - 1));
        }
        let others = self.below(4);
        self.operator(others, depth - 1)
    }

    fn deep(&mut self) -> Rewrite<u32> {
        let levels = self.below(100);
        (0..levels).fold(self.leaf(), |inner, _| match self.below(4) {
            0 => Union(NonEmpty::one(inner)),
            1 => Intersection(nonempty![self.leaf(), inner]),
            2 => exclusion(inner, self.leaf()),
            _ => exclusion(self.leaf(), inner),
        })
    }

    fn rewrite(&mut self) -> Rewrite<u32> {
        match self.below(100) {
            0 | 1 => {
                let others = self.below(200);
                self.operator(others, 0)
            }
            2 => self.deep(),
            _ => self.bushy(5),
        }
    }
}

fn exclusion(base: Rewrite<u32>, excluded: Rewrite<u32>) -> Rewrite<u32> {
    Exclusion(Box::new(base), Box::new(excluded))
}

fn edge_cases() -> Vec<Rewrite<u32>> {
    let (parent, viewer, editor, banned) = (3, 4, 5, 9);
    let editor_or_this = || Union(nonempty![This, Computed(editor)]);
    vec![
        This,
        editor_or_this(),
        exclusion(editor_or_this(), Computed(banned)),
        Union(nonempty![
            This,
            FactTo {
                factset: parent,
                computed: viewer
            }
        ]),
        Union(nonempty![
            Computed(editor),
            Union(nonempty![Computed(banned), Computed(viewer)])
        ]),
        Union(nonempty![
            Union(nonempty![Computed(editor), Computed(banned)]),
            Computed(viewer)
        ]),
        Union(nonempty![
            Computed(editor),
            Computed(banned),
            Computed(viewer)
        ]),
        exclusion(Computed(editor), Computed(banned)),
        exclusion(Computed(banned), Computed(editor)),
        exclusion(
            exclusion(Computed(editor), Computed(banned)),
            Computed(viewer),
        ),
        exclusion(
            Computed(editor),
            exclusion(Computed(banned), Computed(viewer)),
        ),
        Union(nonempty![Computed(editor)]),
        Intersection(nonempty![Computed(editor)]),
        Computed(viewer),
        Computed(0),
        Computed(u32::MAX),
        Computed(16_909_060),
        (0..LARGE).fold(Computed(editor), |base, _| {
            exclusion(base, Computed(banned))
        }),
        (0..LARGE).fold(Computed(banned), |excluded, _| {
            exclusion(Computed(editor), excluded)
        }),
        Union(NonEmpty::with_rest(
            This,
            (1..LARGE).map(Computed).collect(),
        )),
        Union(nonempty![Computed(editor), Computed(editor)]),
        exclusion(Computed(editor), Computed(editor)),
        Intersection(nonempty![Computed(editor), Computed(viewer)]),
    ]
}

fn write_tree(line: &mut String, rewrite: &Rewrite<u32>) -> Result<(), Failure> {
    match rewrite {
        This => line.push_str("this "),
        Computed(relation) => write!(line, "computed {relation} ")?,
        FactTo { factset, computed } => write!(line, "fact-to {factset} {computed} ")?,
        Union(operands) => write_operator(line, "union", operands)?,
        Intersection(operands) => write_operator(line, "intersection", operands)?,
        Exclusion(base, excluded) => {
            line.push_str("exclusion ");
            write_tree(line, base)?;
            write_tree(line, excluded)?;
        }
    }
    Ok(())
}

fn write_operator(
    line: &mut String,
    operator: &str,
    operands: &[Rewrite<u32>],
) -> Result<(), Failure> {
    write!(line, "( {operator} ")?;
    for operand in operands {
        write_tree(line, operand)?;
    }
    line.push_str(") ");
    Ok(())
}

fn case(rewrite: &Rewrite<u32>) -> Result<String, Failure> {
    let words = compile(rewrite)?;
    let mut line = String::new();
    write_tree(&mut line, rewrite)?;
    line.pop();
    line.push('\t');
    let spelled: Vec<String> = words.iter().map(u32::to_string).collect();
    line.push_str(&spelled.join(" "));
    line.push('\t');
    for byte in bytes(&words) {
        write!(line, "{byte:02x}")?;
    }
    Ok(line)
}

fn main() -> Result<(), Failure> {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let [seed, count, path] = arguments.as_slice() else {
        return Err("usage: lean-cases <seed> <count> <file>".into());
    };
    let mut rng = Rng(seed.parse()?);
    let count: usize = count.parse()?;
    let edges = edge_cases();
    let random = count
        .checked_sub(edges.len())
        .ok_or("fewer cases than the edge cases")?;
    let mut file = BufWriter::new(File::create(path)?);
    let random = iter::repeat_with(|| rng.rewrite()).take(random);
    for rewrite in edges.into_iter().chain(random) {
        writeln!(file, "{}", case(&rewrite)?)?;
    }
    file.flush()?;
    Ok(())
}
