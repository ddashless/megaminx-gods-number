import Megaminx.Defs
/-! # The joined search

Facelets: edge `e` has facelets `2 e` and `2 e + 1`, corner `c` has facelets `3 c`, `3 c + 1`, `3 c + 2`.
Pieces are numbered by their lowest face, so the pieces that the faces `0 .. a - 1` can move come first. -/
namespace Megaminx
set_option compiler.extract_closed false

/-- `f (n - 1) (... (f 0 a))` -/
@[specialize] def loop {α : Type} (f : Nat → α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f n (loop f n a)

/-- Does `p` hold for all numbers below `n`? -/
def below : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && below n p

@[inline] def rd (A : Array Nat) (i : Nat) : Nat := A.getD i 0

/-- Powers of two from a table: shifts of `Nat` are slow in compiled Lean. -/
def pows : Array Nat := #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744, 576460752303423488, 1152921504606846976, 2305843009213693952]
@[inline] def pow2 (i : Nat) : Nat := if i < 62 then rd pows i else 2 ^ i

def edgeSt : Array Nat := ((List.range 60).filter fun e => e < other e).foldl (fun A e => (A.push (60 + e)).push (60 + other e)) #[]
def cornerSt : Array Nat := ((List.range 60).filter fun p => p < mate p && p < mate (mate p)).foldl
  (fun A p => ((A.push p).push (mate p)).push (mate (mate p))) #[]
def find (A : Array Nat) (s : Nat) : Nat := pos s A.toList
/-- Turn number `m` turns face `m / 4` by `m % 4 + 1` fifths. -/
def turnOf (m : Nat) : Turn := (m / 4, m % 4 + 1)
/-- Tables: facelet `l` goes to entry `60 * m + l` under turn number `m`. -/
def mkMap (st : Array Nat) : Array Nat := Array.ofFn (n := 2880) fun i =>
  let t := turnOf (i.val / 60); find st (spin t.1 t.2 (rd st (i.val % 60)))
def EM : Array Nat := mkMap edgeSt
def CM : Array Nat := mkMap cornerSt

/-- Edges and corners that the faces `0 .. a - 1` can move. -/
def nEdge (a : Nat) : Nat := ((List.range 30).filter fun e => rd edgeSt (2 * e) - 60 < 5 * a).length
def nCorner (a : Nat) : Nat := ((List.range 20).filter fun c => rd cornerSt (3 * c) < 5 * a).length

/-- A stage from faces `0 .. a-1` to faces `0 .. b-1`. -/
structure Stage where
  a : Nat
  b : Nat
  kE : Nat
  kC : Nat
  /-- numbers of facelets in use -/
  nE : Nat
  nC : Nat
def mkStage (a b : Nat) : Stage := ⟨a, b, nEdge a - nEdge b, nCorner a - nCorner b, 2 * nEdge a, 3 * nCorner a⟩

/-- Follow a facelet along a sequence of turn numbers. -/
def follow (M : Array Nat) : List Nat → Nat → Nat
  | [], l => l
  | m :: w, l => follow M w (rd M (60 * m + l))

/-! ## Words of bits, one bit for each place of the last corner -/

/-- Table for `pull`: ten blocks of 64 entries. Entry `v` of block `k` collects the `i < n` whose image is a set bit of `v` in block `k`. -/
def pullTab (g : Nat → Nat) (n : Nat) : Array Nat :=
  let one := loop (fun i (A : Array Nat) => A.modify (g i) (· ||| pow2 i)) n (mkArray 60 0)
  let rec block (k : Nat) : (r v : Nat) → Array Nat → Array Nat
    | 0, _, A => A
    | r + 1, v, A =>
      let x := if v = 0 then 0 else
        let j := v.log2
        rd A (64 * k + (v - pow2 j)) ||| rd one (6 * k + j)
      block k r (v + 1) (A.push x)
  loop (fun k A => block k 64 0 A) 10 (Array.mkEmpty 640)
/-- Bit `i` of the result is bit `g i` of `w`. -/
def pull (T : Array Nat) : (r k w : Nat) → Nat → Nat
  | 0, _, _, x => x
  | r + 1, k, w, x => if w = 0 then x else pull T r (k + 64) (w / 64) (x ||| rd T (k + (w &&& 63)))

/-! ## Sets of positions of the second stage -/

/-- Mixed radix digits of the tracked edges, moved by `f`. -/
def moveE (f : Nat → Nat) (n : Nat) : (k e : Nat) → Nat
  | 0, _ => 0
  | k + 1, e => moveE f n k (e / n) * n + f (e % n)
def distinct (q n : Nat) : (k e : Nat) → List Nat → Bool
  | 0, _, _ => true
  | k + 1, e, used => !used.contains (e % n / q) && distinct q n k (e / n) (e % n / q :: used)

/-- The second stage. A position is a row (edges, and flips where needed), a place of the first of two tracked
corners (or 0), and a bit for the place of the last corner. -/
structure Space where
  a : Nat
  nC : Nat
  two : Bool
  n1 : Nat
  nRow : Nat
  /-- what a map of edge facelets does to a row -/
  row : (Nat → Nat) → Nat → Nat
  /-- the same with prepared tables -/
  prep : (Nat → Nat) → Array Nat
  act : Array Nat → Nat → Nat
  ok : Nat → Bool
  home : Nat
def homeDigits (q n : Nat) : (k last : Nat) → Nat
  | 0, _ => 0
  | k + 1, last => homeDigits q n k (last - 1) * n + q * last

def plain (S : Stage) : Space where
  a := S.a
  nC := S.nC
  two := S.kC == 2
  n1 := if S.kC = 2 then S.nC else 1
  nRow := S.nE ^ S.kE
  row f := moveE f S.nE S.kE
  prep f := Array.ofFn (n := S.nE) fun i => f i
  act A := moveE (rd A) S.nE S.kE
  ok e := distinct 2 S.nE S.kE e []
  home := homeDigits 2 S.nE S.kE (S.nE / 2 - 1)

/-- Reference side of an edge facelet: turns of faces 0 and 1 never change it. -/
def ref (l : Nat) : Nat :=
  let p := rd edgeSt l - 60; let q := other p
  let one := if q / 5 = 0 then 0 else if p / 5 = 0 then 1 else if q / 5 = 1 then 1 else if p / 5 = 1 then 0 else l % 2
  one
def refs : Array Nat := Array.ofFn (n := 60) fun i => ref i
/-- Image of the first `k` flips. -/
def flips (f : Nat → Nat) : (k fl : Nat) → Nat
  | 0, _ => 0
  | k + 1, fl => flips f k fl ^^^ (((fl >>> k) + rd refs (f (2 * k)) + rd refs (2 * k)) % 2) <<< (f (2 * k) / 2)
def parity : (k fl : Nat) → Nat
  | 0, _ => 0
  | k + 1, fl => (parity k fl + (fl >>> k)) % 2
/-- Rows of the step from 3 to 2 faces: places of three edges among 12, and flips of the first 11 places. -/
def flipRow (f : Nat → Nat) (e : Nat) : Nat :=
  let fl := e % 2048
  moveE (fun p => f (2 * p) / 2) 12 3 (e / 2048) * 2048 + flips f 12 (fl + 2048 * parity 11 fl) % 2048
def flipPrep (f : Nat → Nat) : Array Nat :=
  let P := Array.ofFn (n := 12) fun p => f (2 * p.val) / 2
  let z := flipRow f 0 % 2048
  let A := loop (fun i A => A.push (flipRow f i % 2048)) 64 P
  loop (fun i A => A.push (z ^^^ (flipRow f (64 * i) % 2048))) 32 A
def flipAct (A : Array Nat) (e : Nat) : Nat :=
  let fl := e % 2048
  moveE (rd A) 12 3 (e / 2048) * 2048 + (rd A (12 + fl % 64) ^^^ rd A (76 + fl / 64))
def flipSpace : Space where
  a := 3
  nC := 30
  two := true
  n1 := 30
  nRow := 1728 * 2048
  row := flipRow
  prep := flipPrep
  act := flipAct
  ok e := distinct 1 12 3 (e / 2048) []
  home := homeDigits 1 12 3 11 * 2048

/-- All bits of a word that belong to real placements. -/
def valid (P : Space) (e c1 : Nat) : Nat :=
  if P.ok e then if P.two then (2 ^ P.nC - 1) ^^^ (7 <<< (3 * (c1 / 3))) else 2 ^ P.nC - 1 else 0

/-- Build an array on all processors. -/
def spawnAll (n s : Nat) (f : Nat → Nat) : (r z : Nat) → List (Task (Array Nat))
  | 0, _ => []
  | r + 1, z => Task.spawn (fun _ => Array.ofFn (n := min s (n - s * z)) fun i => f (s * z + i.val)) :: spawnAll n s f r (z + 1)
def gather : List (Task (Array Nat)) → Array Nat → Array Nat
  | [], A => A
  | t :: l, A => gather l (A ++ t.get)
def buildA (n : Nat) (f : Nat → Nat) : Array Nat := gather (spawnAll n ((n + 63) / 64) f 64 0) (Array.mkEmpty n)

def start (P : Space) : Array Nat :=
  let e := P.home
  let c1 := if P.two then P.nC - 6 else 0
  buildA (P.nRow * P.n1) fun i => if i = e * P.n1 + c1 then 1 <<< (P.nC - 3) else 0

/-- One more turn. -/
def spread (P : Space) (B : Array Nat) : Array Nat :=
  let rows : Array (Array Nat) := Array.ofFn (n := 4 * P.a) fun m => P.prep (fun i => rd EM (60 * m.val + i))
  let tabs : Array (Array Nat) := Array.ofFn (n := 4 * P.a) fun m => pullTab (fun i => rd CM (60 * m.val + i)) P.nC
  buildA (P.nRow * P.n1) fun i =>
    let e := i / P.n1; let c1 := i % P.n1
    let rec go : Nat → Nat → Nat
      | 0, x => x
      | m + 1, x =>
        let e' := P.act (rows.getD m #[]) e
        let c' := if P.two then rd CM (60 * m + c1) else 0
        let w := rd B (e' * P.n1 + c')
        go m (if w = 0 then x else pull (tabs.getD m #[]) 10 0 w x)
    let x := rd B i
    if x = valid P e c1 then x else go (4 * P.a) x
/-- Levels `t, t + 1, ...`; those below `lo` are not kept. -/
def levels (P : Space) (lo : Nat) : (n t : Nat) → (B : Array Nat) → Array (Array Nat) → Array (Array Nat)
  | 0, _, B, L => L.push B
  | n + 1, t, B, L => levels P lo n (t + 1) (spread P B) (L.push (if t < lo then #[] else B))
def padTo (B : Array Nat) : Nat → Array (Array Nat) → Array (Array Nat)
  | 0, L => L
  | n + 1, L => padTo B n (L.push B)

/-- Positions still open: indices of words, and the words. -/
structure Open where
  ix : Array Nat
  w : Array Nat
def openOf (P : Space) (B : Array Nat) : Open :=
  let n := P.nRow * P.n1
  let rec go : Nat → Nat → Open → Open
    | 0, _, R => R
    | r + 1, i, ⟨ix, w⟩ =>
      let x := valid P (i / P.n1) (i % P.n1) ^^^ rd B i
      go r (i + 1) (if x = 0 then ⟨ix, w⟩ else ⟨ix.push i, w.push x⟩)
  go n 0 ⟨#[], #[]⟩

/-- Clear the bits `i` of `w` for which bit `g i` of `u` is set. -/
def clearBits (g : Nat → Nat) (u : Nat) : (r : Nat) → (rest w : Nat) → Nat
  | 0, _, w => w
  | r + 1, rest, w => if rest = 0 then w else
    let i := rest.log2
    clearBits g u r (rest - pow2 i) (if u / pow2 (g i) % 2 = 1 then w ^^^ pow2 i else w)

/-- Keep only the positions that the map `(fe, fc)` does not bring into `B`. -/
def keepBig (P : Space) (B fe fc T : Array Nat) (ix w : Array Nat) : (r j e0 b0 : Nat) → Open → Open
  | 0, _, _, _, R => R
  | r + 1, j, e0, b0, ⟨ix', w'⟩ =>
    let i := rd ix j; let x := rd w j
    let e := i / P.n1; let c1 := i % P.n1
    let b := if e = e0 then b0 else P.act fe e * P.n1
    let u := rd B (b + (if P.two then rd fc c1 else 0))
    let y := if u = 0 then x else x &&& (x ^^^ pull T 10 0 u 0)
    keepBig P B fe fc T ix w r (j + 1) e b (if y = 0 then ⟨ix', w'⟩ else ⟨ix'.push i, w'.push y⟩)
def keepSmall (P : Space) (B : Array Nat) (fe fc : Nat → Nat) (ix w : Array Nat) : (r j : Nat) → Open → Open
  | 0, _, R => R
  | r + 1, j, ⟨ix', w'⟩ =>
    let i := rd ix j; let x := rd w j
    let u := rd B (P.row fe (i / P.n1) * P.n1 + (if P.two then fc (i % P.n1) else 0))
    let y := clearBits fc u 64 x x
    keepSmall P B fe fc ix w r (j + 1) (if y = 0 then ⟨ix', w'⟩ else ⟨ix'.push i, w'.push y⟩)

/-! ## First stage: which words solve it -/

/-- Distances of the first stage, only used to find words. -/
structure Guide where
  nEr : Nat
  nCr : Nat
  D : ByteArray
  te : Array (Array Nat)
  tc : Array (Array Nat)
  /-- turns that do not raise, and that lower, the distance -/
  le : Array Nat
  lt : Array Nat
  /-- turns worth trying after a turn of each face -/
  after : Array Nat
def mkGuide (S : Stage) : Guide := Id.run do
  let nEr := S.nE ^ S.kE; let nCr := S.nC ^ S.kC
  let te := Array.ofFn (n := 4 * S.a) fun m => Array.ofFn (n := nEr) fun e => moveE (fun l => rd EM (60 * m.val + l)) S.nE S.kE e.val
  let tc := Array.ofFn (n := 4 * S.a) fun m => Array.ofFn (n := nCr) fun c => moveE (fun l => rd CM (60 * m.val + l)) S.nC S.kC c.val
  let mut D := ByteArray.mkEmpty (nEr * nCr)
  for _ in [0:nEr * nCr] do D := D.push 255
  let s := homeDigits 2 S.nE S.kE (S.nE / 2 - 1) * nCr + homeDigits 3 S.nC S.kC (S.nC / 3 - 1)
  D := D.set! s 0
  let mut fr := #[s]
  let mut d := 0
  while fr.size > 0 do
    let mut nx := #[]
    d := d + 1
    for x in fr do
      for m in [0:4 * S.a] do
        let y := rd (te.getD m #[]) (x / nCr) * nCr + rd (tc.getD m #[]) (x % nCr)
        if D.get! y == 255 then
          D := D.set! y d.toUInt8
          nx := nx.push y
    fr := nx
  let D' := D
  let mask (strict : Nat) := buildA (nEr * nCr) fun x => (List.range (4 * S.a)).foldl (fun r m =>
    if (D'.get! (rd (te.getD m #[]) (x / nCr) * nCr + rd (tc.getD m #[]) (x % nCr))).toNat + strict ≤ (D'.get! x).toNat then r + pow2 m else r) 0
  let after := Array.ofFn (n := 13) fun l => (List.range 48).foldl (fun r m =>
    let f := m / 4
    if f = l.val || (f < l.val && l.val < 12 && !(ring f).contains l.val) then r else r + pow2 m) 0
  return { nEr, nCr, D, te, tc, le := mask 0, lt := mask 1, after }

/-- Does the word bring the tracked pieces from `(e, c)` home? -/
def solves (S : Stage) (w : List Nat) (e c : Nat) : Bool :=
  w.all (fun m => decide (m < 4 * S.a)) &&
  moveE (follow EM w) S.nE S.kE e == homeDigits 2 S.nE S.kE (S.nE / 2 - 1) &&
  moveE (follow CM w) S.nC S.kC c == homeDigits 3 S.nC S.kC (S.nC / 3 - 1)

def invMap (M : Array Nat) (w : List Nat) : Array Nat :=
  loop (fun l A => A.setD (follow M w l) l) 60 (mkArray 60 0)

structure Ctx where
  P : Space
  /-- `L[t]`: positions known to be within `t` turns -/
  L : Array (Array Nat)
  T : Nat
  big : Nat

/-- Follow a facelet along a word that is stored backwards. -/
def fw (M : Array Nat) : List Nat → Nat → Nat
  | [], l => l
  | m :: p, l => rd M (60 * m + fw M p l)

/-- Does the map solve any of the open positions? -/
def hits (P : Space) (B : Array Nat) (fe fc : Nat → Nat) (ix w : Array Nat) : (r j : Nat) → Bool
  | 0, _ => false
  | r + 1, j =>
    let i := rd ix j
    let u := rd B (P.row fe (i / P.n1) * P.n1 + (if P.two then fc (i % P.n1) else 0))
    if u = 0 then hits P B fe fc ix w r (j + 1) else
      let x := rd w j
      if clearBits fc u 64 x x = x then hits P B fe fc ix w r (j + 1) else true

/-- Use the word `w` (backwards) on the open positions. `ie`, `ic` undo the first word. -/
def leaf (X : Ctx) (ie ic : Array Nat) (S1 : Stage) (e0 c0 : Nat) (path : List Nat) (len : Nat) (R : Open) : Open :=
  let B := X.L.getD (X.T - len) #[]
  -- a word that solves nothing new needs no check
  if R.ix.size ≤ X.big && !hits X.P B (fun l => fw EM path (rd ie l)) (fun l => fw CM path (rd ic l)) R.ix R.w R.ix.size 0 then R else
  if !(solves S1 path.reverse e0 c0 && decide (path.reverse.length ≤ len ∧ len ≤ X.T)) then R else if R.ix.size > X.big then
    let fe := X.P.prep fun l => fw EM path (rd ie l)
    let fc := Array.ofFn (n := X.P.nC) fun l => fw CM path (rd ic l.val)
    keepBig X.P B fe fc (pullTab (rd fc) X.P.nC) R.ix R.w R.ix.size 0 0 (X.P.act fe 0 * X.P.n1) ⟨#[], #[]⟩
  else keepSmall X.P B (fun l => fw EM path (rd ie l)) (fun l => fw CM path (rd ic l)) R.ix R.w R.ix.size 0 ⟨#[], #[]⟩

/-- All words of `n` more turns that solve the first stage. -/
def dfs (X : Ctx) (G : Guide) (ie ic : Array Nat) (S1 : Stage) (e0 c0 len : Nat) : (n : Nat) → (last : Nat) → (path : List Nat) → (e c : Nat) → Open → Open
  | 0, _, path, _, _, R => leaf X ie ic S1 e0 c0 path len R
  | n + 1, last, path, e, c, R =>
    let x := e * G.nCr + c
    let d := (G.D.get! x).toNat
    -- a last turn has to solve something
    if n = 0 && d = 0 then R else
    let ms := (if d < n then 281474976710655 else if d = n then rd G.le x else rd G.lt x) &&& rd G.after last
    let rec go : Nat → Nat → Open → Open
      | 0, _, R => R
      | r + 1, ms, R =>
        if ms = 0 then R else if R.ix.size = 0 then R else
        let m := ms.log2
        go r (ms - pow2 m) (if m < G.te.size then dfs X G ie ic S1 e0 c0 len n (m / 4) (m :: path) (rd (G.te.getD m #[]) e) (rd (G.tc.getD m #[]) c) R else R)
    go 48 ms R

/-- One shortest word. -/
def firstWord (G : Guide) : (n e c : Nat) → List Nat
  | 0, _, _ => []
  | n + 1, e, c =>
    let ok := fun m => (G.D.get! (rd (G.te.getD m #[]) e * G.nCr + rd (G.tc.getD m #[]) c)).toNat ≤ n
    match (List.range G.te.size).find? ok with
    | none => []
    | some m => m :: firstWord G n (rd (G.te.getD m #[]) e) (rd (G.tc.getD m #[]) c)

/-- Lengths one after the other, until nothing is open. -/
def lengths (X : Ctx) (G : Guide) (ie ic : Array Nat) (S1 : Stage) (e c : Nat) : (r len : Nat) → Open → Open
  | 0, _, R => R
  | r + 1, len, R => if R.ix.size = 0 then R else lengths X G ie ic S1 e c r (len + 1) (dfs X G ie ic S1 e c len len 12 [] e c R)

/-- Is every position with first stage `(e, c)` within `T` turns of the target? `O` holds the open positions for the levels from `lo` on. -/
def one (X : Ctx) (G : Guide) (lo : Nat) (O : Array Open) (S1 : Stage) (e c : Nat) : Bool :=
  let d := (G.D.get! (e * G.nCr + c)).toNat
  let w := firstWord G d e c
  solves S1 w e c && decide (w.length ≤ d ∧ d + lo ≤ X.T ∧ X.T - d - lo < O.size) && (
    let R := O.getD (X.T - d - lo) ⟨#[], #[]⟩
    R.ix.size = 0 || (lengths X G (invMap EM w) (invMap CM w) S1 e c (X.T + 1 - d) d R).ix.size = 0)

def opens (P : Space) (L : Array (Array Nat)) (lo n : Nat) : Array Open := Array.ofFn (n := n) fun t => openOf P (L.getD (lo + t.val) #[])

/-- Part `k` of `K` of a joined search: from stage `S1` through the space `P` in at most `T` turns.
`m` is the number of levels, and levels below `lo` are not kept. -/
def search (S1 : Stage) (P : Space) (T m lo K k : Nat) : Bool :=
  let B := start P
  let L := levels P lo m 0 B #[]
  let L := padTo (L.getD m #[]) (T - m) L
  let X := Runtime.markPersistent (Ctx.mk P L T 64)
  let O := Runtime.markPersistent (opens P X.L lo (T + 1 - lo))
  let G := Runtime.markPersistent (mkGuide S1)
  let S1 := Runtime.markPersistent S1
  let ts := (List.range 256).map fun z => Task.spawn fun _ => below (S1.nE ^ S1.kE) fun e =>
    e % K != k || e / K % 256 != z || !distinct 2 S1.nE S1.kE e [] ||
      below (S1.nC ^ S1.kC) fun c => !distinct 3 S1.nC S1.kC c [] || one X G lo O S1 e c
  ts.all Task.get
end Megaminx
