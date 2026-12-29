import Megaminx.Parity
/-! # Tables that number the positions of two faces -/
namespace Megaminx.Two
set_option compiler.extract_closed false

/-- Checks `P` for all lists of `k` more digits below `n`, as far as `ok` lets them grow. -/
@[specialize] def every (n : Nat) (ok P : List Nat → Bool) : Nat → List Nat → Bool
  | 0, l => P l
  | k + 1, l => below n fun v => !ok (v :: l) || every n ok P k (v :: l)
/-- `f (k - 1), ..., f 0` -/
def digs (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => f k :: digs f k
def at' (l : List Nat) (k i : Nat) : Nat := l.getD (k - 1 - i) 0


def newHead : List Nat → Bool
  | [] => true
  | v :: l => !l.contains v

/-- `f (i + r - 1) (... (f i a))` -/
@[specialize] def up {α : Type} (f : Nat → α → α) : (r i : Nat) → α → α
  | 0, _, a => a
  | r + 1, i, a => up f r (i + 1) (f i a)

/-- All even arrangements, one after the other. -/
def listEven (n : Nat) : (k : Nat) → List Nat → Array Nat → Array Nat
  | 0, l, A => if inv n (at' l n) % 2 = 0 then up (fun i A => A.push (at' l n i)) n 0 A else A
  | k + 1, l, A => up (fun v A => if newHead (v :: l) then listEven n k (v :: l) A else A) n 0 A
def key (n : Nat) (f : Nat → Nat) : Nat := idx n 6 f
def mkRank (n cnt : Nat) (V : Array Nat) : Array Nat :=
  up (fun x A => A.setD (key n fun i => rd V (n * x + i)) x) cnt 0 (mkArray (n ^ 6) 0)
def V9 : Array Nat := listEven 9 9 [] (Array.mkEmpty 1632960)
def V8 : Array Nat := listEven 8 8 [] (Array.mkEmpty 161280)
def T8 : Array Nat := mkRank 8 20160 V8
/-- The first six places fix all but three neighbouring numbers. An entry holds a third of the number and, for each value
of the seventh place, two bits for the rest. -/
def T9 : Array Nat := up (fun x A =>
  let f := fun i => rd V9 (9 * x + i); let k := key 9 f
  A.setD k (((x / 3) <<< 18) ||| (rd A k &&& 262143) ||| ((x % 3) <<< (2 * f 6)))) 181440 0 (mkArray (9 ^ 6) 0)
/-- The number that belongs to an entry and the value of the seventh place. -/
@[inline] def pick (w v : Nat) : Nat := w / 262144 * 3 + w / pow2 (2 * v) % 4
def rankE (f : Nat → Nat) : Nat := pick (rd T9 (key 9 f)) (f 6)
def rankP (f : Nat → Nat) : Nat := rd T8 (key 8 f)
def rankOK (n cnt : Nat) (V : Array Nat) (R : (Nat → Nat) → Nat) : Bool :=
  every n newHead (fun l =>
    let f := at' l n
    inv n f % 2 != 0 || (let x := R f; decide (x < cnt) && below n fun i => rd V (n * x + i) == f i)) n []

def V3 : Array Nat := Array.ofFn (n := 17496) fun i =>
  let W := i.val / 8; let d := fun j => W / 3 ^ (6 - j) % 3
  if i.val % 8 < 7 then d (i.val % 8) else (21 - sum 7 d) % 3
def rankW (w : Nat → Nat) : Nat := idx 3 7 w

/-- Twist of the corner that is at place `s`, if corner `i` has gone to facelet `f i`. -/
def twAt (f : Nat → Nat) (s : Nat) : Nat := loop (fun i a => if f i / 3 = s then f i % 3 else a) 8 0

/-- Where facelet `3 i` goes. -/
def img (c i : Nat) : Nat := let p := rd V8 (8 * (c / 2187) + i); 3 * p + rd V3 (8 * (c % 2187) + p)

def p3 : Array Nat := #[729, 243, 81, 27, 9, 3, 1, 0]
/-- Number of the position whose corner `i` has gone to facelet `f i`. -/
def rankC (f : Nat → Nat) : Nat :=
  let A := Array.ofFn (n := 8) fun i => f i
  rankP (fun i => rd A i / 3) * 2187 + sum 8 fun i => rd A i % 3 * rd p3 (rd A i / 3)


end Megaminx.Two
