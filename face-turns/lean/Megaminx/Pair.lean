import Megaminx.Index
/-! # Two faces: the search

A position of faces 0 and 1 is a corner number `c` (44089920 of them) and an edge number `e` (181440).
Words `A.. B.. A..` that start and end with face 0 come in cells: turning face 0 at either end only changes the ends.
Cells, inversion and a mirror leave 444535 kinds of corner numbers. For each of them one row of bits says for which edge
numbers a word with at most 19 turns between two turns of face 0 is known. -/
namespace Megaminx.Two
set_option compiler.extract_closed false

/-- A symmetry of the puzzle: what it does to turns, edge facelets and corner facelets. -/
structure Sym where
  t : Array Nat
  e : Array Nat
  c : Array Nat
/-- The symmetry that takes face `f` to `fs f`; turns change direction if `rev`. -/
def mkSym (fs : List Nat) (rev : Bool) : Sym :=
  let f := fun i => fs.getD i 0
  -- a facelet is known by its own face and the other faces of its piece
  let eS := fun l => let p := rd edgeSt l - 60; [f (p / 5), f (other p / 5)]
  let eT := fun l => let p := rd edgeSt l - 60; [p / 5, other p / 5]
  let cT := fun l => let p := rd cornerSt l; [p / 5, mate p / 5, mate (mate p) / 5]
  let cS := fun l => let p := rd cornerSt l; [f (p / 5), f (mate p / 5), f (mate (mate p) / 5)]
  let same := fun (a b : List Nat) => a.head? == b.head? && b.all a.contains
  { t := Array.ofFn (n := 48) fun m => 4 * f (m.val / 4) + (if rev then 3 - m.val % 4 else m.val % 4)
    e := Array.ofFn (n := 60) fun l => loop (fun j a => if eT j == eS l.val then j else a) 60 0
    c := Array.ofFn (n := 60) fun l => loop (fun j a => if same (cT j) (cS l.val) then j else a) 60 0 }
/-- Keeps the faces 0 and 1. -/
def mir : Sym := mkSym [0, 1, 5, 4, 3, 2, 7, 6, 10, 9, 8, 11] true
/-- Exchanges the faces 0 and 1. -/
def swp : Sym := mkSym [1, 0, 2, 7, 6, 5, 4, 3, 8, 11, 10, 9] true

/-! ## Turns of numbers -/
def cImg (c l : Nat) : Nat := let x := img c (l / 3); 3 * (x / 3) + (x % 3 + l % 3) % 3
def eImg (e i : Nat) : Nat := rd V9 (9 * e + i)

def TP : Array Nat := buildA 161280 fun i => rankP fun j => rd CM (60 * (i % 8) + 3 * rd V8 (8 * (i / 8) + j)) / 3
def TW : Array Nat := buildA 17496 fun i => rankW (twAt fun s => rd CM (60 * (i % 8) + (3 * s + rd V3 (8 * (i / 8) + s))))
@[inline] def cTurn (c k : Nat) : Nat := rd TP (c / 2187 * 8 + k) * 2187 + rd TW (c % 2187 * 8 + k)
def eTurn (e k : Nat) : Nat := rankE fun i => rd EM (60 * k + 2 * eImg e i) / 2
def cHome : Nat := rankC fun i => 3 * i
def eHome : Nat := rankE fun i => i
def cWord (c : Nat) (w : List Nat) : Nat := w.foldl cTurn c
def eWord (e : Nat) (w : List Nat) : Nat := w.foldl eTurn e
/-- A turn before the position. -/
def cPre (k c : Nat) : Nat := rankC fun i => cImg c (rd CM (60 * k + 3 * i))
def ePre (k e : Nat) : Nat := rankE fun i => eImg e (rd EM (60 * k + 2 * i) / 2)
def cInv (c : Nat) : Nat :=
  let A := Array.ofFn (n := 8) fun i => img c i
  rankC fun s => loop (fun i a => if rd A i / 3 = s then 3 * i + (3 - rd A i % 3) % 3 else a) 8 0
def eInv (e : Nat) : Nat := rankE fun s => loop (fun i a => if eImg e i = s then i else a) 9 0
def cSym (S : Sym) (c : Nat) : Nat := rankC fun i => rd S.c (cImg c (rd S.c (3 * i)))
def eSym (S : Sym) (e : Nat) : Nat := rankE fun i => rd S.e (2 * eImg e (rd S.e (2 * i) / 2)) / 2

/-- Turn of face 0 by `a` fifths, as a word. -/
def pw (a : Nat) : List Nat := if a % 5 = 0 then [] else [a % 5 - 1]
def pwB (a : Nat) : List Nat := if a % 5 = 0 then [] else [a % 5 + 3]
def cX (X c : Nat) : Nat := if X = 0 then c else if X = 1 then cInv c else if X = 2 then cSym mir c else cSym mir (cInv c)
def eX (X e : Nat) : Nat := if X = 0 then e else if X = 1 then eInv e else if X = 2 then eSym mir e else eSym mir (eInv e)
def cPw (a c : Nat) : Nat := (pw a).foldr cPre c
def ePw (a e : Nat) : Nat := (pw a).foldr ePre e
/-- Change number `t = a + 5 b + 25 X`: apply `X`, then put `a` fifths of face 0 before and `b` fifths after. -/
def cCh (t c : Nat) : Nat := cWord (cPw (t % 5) (cX (t / 25) c)) (pw (t / 5))

/-! ## Representatives -/
structure Reps where
  nf : Array Nat
  rs : Array Nat
/-- `nf c = 100 r + t` when change `t` takes `c` to representative `r`. -/
def mkReps (_ : Unit) : Reps := up (fun c ⟨nf, rs⟩ => if rd nf c = 0 then
    let r := rs.size
    let y := Array.ofFn (n := 25) fun ab => cWord (cPw (5 - ab.val % 5) c) (pw (5 - ab.val / 5))
    ⟨up (fun t A => let z := cX (t / 25) (rd y (t % 25)); if rd A z = 0 then A.setD z (100 * (r + 1) + t) else A) 100 0 nf, rs.push c⟩ else ⟨nf, rs⟩)
  44089920 0 ⟨mkArray 44089920 0, #[]⟩
def nReps : Nat := 444535
def checkAll (n s : Nat) (p : Nat → Bool) : Bool :=
  -- blocks of `s` on all processors
  let ts := (List.range (n / s + 1)).map fun b => Task.spawn fun _ => below s fun i => decide (n ≤ s * b + i) || p (s * b + i)
  ts.all Task.get
def repsOK (R : Reps) : Bool := checkAll 44089920 44090 fun c =>
  let v := rd R.nf c; decide (100 ≤ v) && decide (v / 100 ≤ nReps) && cCh (v % 100) c == rd R.rs (v / 100 - 1)

/-! ## Bits -/
@[inline] def bit (B : ByteArray) (x : Nat) : Bool := if h : x / 8 < B.size then B.get ⟨x / 8, h⟩ &&& (1 <<< UInt8.ofNat (x % 8)) != 0 else false
@[inline] def setBit (B : ByteArray) (x : Nat) : ByteArray :=
  if h : x / 8 < B.size then B.set ⟨x / 8, h⟩ (B.get ⟨x / 8, h⟩ ||| (1 <<< UInt8.ofNat (x % 8))) else B

/-! ## Words from the end, sorted by corner number -/
structure Back where
  st : Array Nat
  /-- edge images: two numbers of three digits, and the seventh image -/
  v : Array Nat
  /-- the word -/
  w : Array Nat
  /-- which cells are not empty; only used to skip quickly -/
  ne : ByteArray
def packE (e : Nat) : Nat := (eImg e 0 * 81 + eImg e 1 * 9 + eImg e 2) + 1024 * (eImg e 3 * 81 + eImg e 4 * 9 + eImg e 5) + 1048576 * eImg e 6
/-- Large tables. They are built once and handed on. -/
structure Tabs where
  /-- `eTurn` -/
  et : Array Nat
  uh : Array Nat
  ut : Array Nat
  u5 : Array Nat
  x : Array Nat
  lr : Array Nat
  rm : Array Nat
  se : Array Nat
/-- All words of `r` more turns, in turn on faces `f` and `1 - f`. -/
@[specialize] def visit {α : Type} (E : Array Nat) (g : Nat → Nat → Nat → α → α) : (r f c e w : Nat) → α → α
  | 0, _, c, e, w, a => g c e w a
  | r + 1, f, c, e, w, a => up (fun k a => visit E g r (1 - f) (cTurn c (4 * f + k)) (rd E (8 * e + (4 * f + k))) (w * 9 + (4 * f + k + 1)) a) 4 0 a
@[specialize] def backs {α : Type} (E : Array Nat) (g : Nat → Nat → Nat → α → α) (a : α) : α :=
  up (fun i a => up (fun p a => visit E g (2 * i + 1) 1 (cWord cHome (pw p)) (eWord eHome (pw p)) p a) 5 0 a) 6 0 a
def mkBack (E : Array Nat) : Back :=
  let cnt := backs E (fun c _ _ A => A.setD (c + 1) (rd A (c + 1) + 1)) (mkArray 44089921 0)
  let st := up (fun i A => A.setD (i + 1) (rd A (i + 1) + rd A i)) 44089920 0 cnt
  let n := rd st 44089920
  -- `pos` is used up from the end of each cell
  let (_, v, w) := backs E (fun c e w (X : Array Nat × Array Nat × Array Nat) =>
      let (P, v, wd) := X
      let j := rd P (c + 1) - 1
      (P.setD (c + 1) j, v.setD j (packE e), wd.setD j w)) (st.push 0, mkArray n 0, mkArray n 0)
  ⟨st, v, w, up (fun c R => if rd st c = rd st (c + 1) then R else setBit R c) 44089920 0 ⟨mkArray 5511240 0⟩⟩
/-- Digits of base 9 are turns, 0 stands for no turn. -/
def unword : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | r + 1, w, l => if w = 0 then l else unword r (w / 9) (if w % 9 = 0 then l else (w % 9 - 1) :: l)
def backOK (B : Back) : Bool := checkAll 44089920 44090 fun c =>
  let s := rd B.st c
  below (rd B.st (c + 1) - s) fun i =>
    let w := unword 12 (rd B.w (s + i)) []
    w.all (fun m => decide (m < 8)) && (decide (w.length ≤ 11) || (decide (w.length ≤ 12) && decide (w.getD 0 9 < 4))) &&
      cWord cHome w == c && packE (eWord eHome w) == rd B.v (s + i)

/-! ## Rows -/
/-- The word that undoes `w`. -/
def invW (w : List Nat) : List Nat := (w.map back).reverse
/-- Four turns in turn on faces 1, 0, 1, 0, by number. -/
def four (i : Nat) : List Nat := [4 + i / 64 % 4, i / 16 % 4, 4 + i / 4 % 4, i % 4]
def fHead (i : Nat) : List Nat := pw (i / 256) ++ four (i % 256)
/-- What the inverse of `w` does to three places at once (first 729 entries), and to one place. -/
def undo (w : List Nat) (i : Nat) : Nat :=
  let q := fun p => follow EM (invW w) (2 * p) / 2
  if i < 729 then q (i / 81) * 81 + q (i / 9 % 9) * 9 + q (i % 9) else 729 + q (i - 729)

/-- Marks the edge numbers that a cell of words from the end gives. -/
@[specialize] def marks (B : Back) (q : Nat → Nat) : (r j : Nat) → ByteArray → ByteArray
  | 0, _, R => R
  | r + 1, j, R =>
    let v := rd B.v j
    let y1 := q (v % 1024); let y2 := q (v / 1024 % 1024); let y := q (729 + v / 1048576) - 729
    marks B q r (j + 1) (setBit R (pick (rd T9 (y1 * 729 + y2)) y))
@[inline] def cellMarks (B : Back) (q : Nat → Nat) (c : Nat) (R : ByteArray) : ByteArray :=
  let s := rd B.st c; marks B q (rd B.st (c + 1) - s) s R
/-- The last four turns `i = 64 k1 + 16 k2 + 4 k3 + k4`. -/
def tails (T : Tabs) (B : Back) (h : Nat) : (r f i P W : Nat) → ByteArray → ByteArray
  | 0, _, i, P, W, R => let c := P * 2187 + W; if bit B.ne c then cellMarks B (fun t => rd T.uh (h * 738 + rd T.ut (i * 738 + t))) c R else R
  | r + 1, f, i, P, W, R =>
    let go := fun k R => tails T B h r (1 - f) (i * 4 + k) (rd TP (P * 8 + (4 * f + k))) (rd TW (W * 8 + (4 * f + k))) R
    go 3 (go 2 (go 1 (go 0 R)))
def row (T : Tabs) (B : Back) (c : Nat) : ByteArray :=
  let R0 := up (fun a R => cellMarks B (fun t => rd T.u5 (a * 738 + t)) (cWord c (pw a)) R) 5 0 ⟨mkArray 22680 0⟩
  up (fun h R => let d := cWord c (fHead h); tails T B h 4 1 0 (d / 2187) (d % 2187) R) 1280 0 R0
def getR (T : Array (Array ByteArray)) (z : Nat) : ByteArray := (T.getD (z / 64) #[]).getD (z % 64) ⟨#[]⟩
def rows (T : Tabs) (B : Back) (rs : Array Nat) (n : Nat) : Array (Array ByteArray) :=
  let ts := Array.ofFn (n := n / 64 + 1) fun b => Task.spawn fun _ => Array.ofFn (n := 64) fun i =>
    if 64 * b.val + i.val < n then row T B (rd rs (64 * b.val + i.val)) else ⟨#[]⟩
  Array.ofFn (n := n / 64 + 1) fun b => (ts.getD b.val (Task.pure #[])).get

/-! ## Putting it together -/
/-- Position number `i` after: no turn (20), or `i / 4` fifths of face 0 and `i % 4 + 1` fifths of face 1. -/
def then2 (i : Nat) : List Nat := if i < 20 then pw (i / 4) ++ [4 + i % 4] else []
def mkTabs (_ : Unit) : Tabs where
  et := buildA 1451520 fun i => eTurn (i / 8) (i % 8)
  uh := buildA 944640 fun i => undo (fHead (i / 738)) (i % 738)
  ut := buildA 188928 fun i => undo (four (i / 738)) (i % 738)
  u5 := buildA 3690 fun i => undo (pw (i / 738)) (i % 738)
  x := buildA 725760 fun i => eX (i / 181440) (i % 181440)
  -- `a` fifths of face 0 before and `b` after
  lr := buildA 4536000 fun i => let ab := i / 181440; eWord (ePw (ab % 5) (i % 181440)) (pw (ab / 5))
  rm := buildA 3810240 fun i => eWord (i % 181440) (then2 (i / 181440))
  se := buildA 181440 (eSym swp)

structure Data where
  T : Tabs
  nf : Array Nat
  rs : Array Nat
  R : Array (Array ByteArray)

/-- Everything needed to ask whether a corner number together with an edge number is marked. -/
structure Look where
  row : ByteArray
  x : Nat
  lr : Nat
  rm : Nat
def look (D : Data) (c rm : Nat) : Look :=
  let v := rd D.nf c; let t := v % 100
  ⟨getR D.R (v / 100 - 1), t / 25 * 181440, t % 25 * 181440, rm * 181440⟩
@[inline] def Look.has (T : Tabs) (L : Look) (e : Nat) : Bool := bit L.row (rd T.lr (L.lr + rd T.x (L.x + rd T.rm (L.rm + e))))
/-- Is the position solved by a word with at most 21 turns between two turns of face 0? -/
def looks (D : Data) (c : Nat) : Array Look := Array.ofFn (n := 21) fun i => look D (cWord c (then2 i.val)) i.val
def has21 (T : Tabs) (Ls : Array Look) (e : Nat) : Bool := !below 21 fun i => !Look.has T (Ls.getD i ⟨⟨#[]⟩, 0, 0, 0⟩) e
/-- The same for words between two turns of face 1. -/
def swap21 (D : Data) (c e : Nat) : Bool := has21 D.T (looks D (cSym swp c)) (rd D.T.se e)

/-- Positions that need a third face: number `181440 c + e`, and a word that makes the position. -/
structure Hard where
  k : Array Nat
  w : Array (List Nat)
def findK (A : Array Nat) (k : Nat) : (r lo n : Nat) → Nat
  | 0, lo, _ => lo
  | r + 1, lo, n => if n ≤ 1 then lo else if rd A (lo + n / 2) ≤ k then findK A k r (lo + n / 2) (n - n / 2) else findK A k r lo (n / 2)
/-- Does `w` only move pieces of faces 0 and 1, without flips? -/
def inOK (w : List Nat) : Bool :=
  w.all (fun m => decide (m < 48)) && (below 60 fun l => (decide (l < 18) || follow EM w l == l) && (decide (l < 24) || follow CM w l == l)) &&
    below 30 fun x => rd refs (follow EM w (2 * x)) == rd refs (2 * x)
def hard (H : Hard) (c e : Nat) : Bool :=
  let w := H.w.getD (findK H.k (181440 * c + e) 20 0 H.k.size) (List.replicate 25 0)
  decide (w.length ≤ 24) && inOK w && (rankC fun i => follow CM w (3 * i)) == c && (rankE fun i => follow EM w (2 * i) / 2) == e

/-- One turn of face 0 (or none) and one of face 1, or the other way round, and then a known word. -/
def after (i : Nat) : List Nat := if i < 20 then pw (i / 4) ++ [4 + i % 4] else pwB (i / 4) ++ [i % 4]
def solv (D : Data) (H : Hard) (c e : Nat) : Bool :=
  !(below 40 fun i =>
    let c' := cWord c (after i); let e' := eWord e (after i)
    !(if i < 20 then swap21 D c' e' else has21 D.T (looks D c') e')) || hard H c e
def cellOK (D : Data) (H : Hard) (z : Nat) : Bool :=
  let c := rd D.rs z
  let L := looks D c
  let S := Array.ofFn (n := 25) fun ab => let c' := cWord (cPw (ab.val % 5) c) (pw (ab.val / 5)); (c', looks D (cSym swp c'))
  below 181440 fun x => has21 D.T L x || below 25 fun ab =>
    let e := rd D.T.lr (ab * 181440 + x); let s := S.getD ab (0, #[])
    has21 D.T s.2 (rd D.T.se e) || solv D H s.1 e
/-- The search with its tables given. -/
def pairs (T : Tabs) (P : Reps) (B : Back) (H : Hard) : Bool :=
  repsOK P && backOK B &&
    let D := Runtime.markPersistent (Data.mk T P.nf P.rs (rows T B P.rs nReps))
    checkAll nReps 64 (cellOK D H)
/-- The whole search over two faces. -/
def twoFaces (H : Hard) : Bool :=
  let T := Runtime.markPersistent (mkTabs ())
  pairs T (Runtime.markPersistent (mkReps ())) (Runtime.markPersistent (mkBack T.et)) (Runtime.markPersistent H)
end Megaminx.Two
