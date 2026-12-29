/-!
# The Megaminx

Faces are `0` (top), `1 .. 5` (upper ring), `6 .. 10` (lower ring) and `11` (bottom).
Every face carries five corner stickers and five edge stickers; centres do not move.
Corner sticker `5 * f + i` lies on face `f` between its `i`-th and `(i+1)`-th neighbour.
Edge sticker `60 + 5 * f + i` lies on face `f` next to its `i`-th neighbour.
-/
namespace Megaminx

/-- The neighbours of each face, clockwise seen from outside. -/
def ring : Nat → List Nat
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 6, 7, 2]
  | 2 => [0, 1, 7, 8, 3]
  | 3 => [0, 2, 8, 9, 4]
  | 4 => [0, 3, 9, 10, 5]
  | 5 => [0, 4, 10, 6, 1]
  | 6 => [11, 7, 1, 5, 10]
  | 7 => [11, 8, 2, 1, 6]
  | 8 => [11, 9, 3, 2, 7]
  | 9 => [11, 10, 4, 3, 8]
  | 10 => [11, 6, 5, 4, 9]
  | 11 => [10, 9, 8, 7, 6]
  | _ => []

def pos (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => if a = b then 0 else pos a l + 1

/-- One step clockwise on the same face (works for corners and edges, as 60 is a multiple of 5). -/
def rot (p : Nat) : Nat := p / 5 * 5 + (p % 5 + 1) % 5

/-- The next sticker on the same corner piece. -/
def mate (p : Nat) : Nat :=
  let a := (ring (p / 5)).getD (p % 5) 0
  let b := (ring (p / 5)).getD ((p % 5 + 1) % 5) 0
  5 * a + pos b (ring a)

/-- The other sticker of an edge piece; `e` counts from 0 to 59. -/
def other (e : Nat) : Nat :=
  let a := (ring (e / 5)).getD (e % 5) 0
  5 * a + pos (e / 5) (ring a)

/-- Turn face `f` clockwise by a fifth. -/
def cw (f p : Nat) : Nat :=
  if p < 60 then
    if p / 5 = f then rot p
    else if mate p / 5 = f then mate (mate (rot (mate p)))
    else if mate (mate p) / 5 = f then mate (rot (mate (mate p)))
    else p
  else if p < 120 then
    if (p - 60) / 5 = f then 60 + rot (p - 60)
    else if other (p - 60) / 5 = f then 60 + other (rot (other (p - 60)))
    else p
  else p

def spin (f : Nat) : Nat → Nat → Nat
  | 0, p => p
  | k + 1, p => cw f (spin f k p)

/-- One move turns a face by 1 to 4 fifths. -/
abbrev Turn := Nat × Nat
def go : List Turn → Nat → Nat
  | [], p => p
  | m :: w, p => go w (spin m.1 m.2 p)

/-- Legal moves that turn only the listed faces. -/
def On (F : List Nat) (w : List Turn) : Prop := ∀ m ∈ w, m.1 ∈ F ∧ 1 ≤ m.2 ∧ m.2 < 5

def all : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- `s` solves the position made by `g`. -/
def Solves (g s : List Turn) : Prop := ∀ p, p < 120 → go s (go g p) = p

/-- Every position made by turning the faces `F` can be solved in `n` turns of the faces `M`. -/
def SolvableWithin (F M : List Nat) (n : Nat) : Prop := ∀ g, On F g → ∃ s, On M s ∧ s.length ≤ n ∧ Solves g s

end Megaminx
