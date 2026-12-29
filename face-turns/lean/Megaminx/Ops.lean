import Megaminx.Cells
/-! # Two faces: what the operations on numbers mean -/
namespace Megaminx.Two

/-- `g` is the position with corner number `c` and edge number `e`. -/
structure At (g : List Nat) (c e : Nat) : Prop where
  i : In g
  c : CornerIs g c
  e : EdgeIs g e

theorem all_get {α} {f : α → Bool} : ∀ {l : List α}, (l.map fun a => Task.spawn fun _ => f a).all Task.get = true → ∀ a ∈ l, f a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, m => by
    rw [List.map_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact all_get h.2 a m
theorem mem_range {n i : Nat} (hi : i < n) : i ∈ List.range n := by
  have key : ∀ n l i, i < n ∨ i ∈ l → i ∈ List.range.loop n l := by
    intro n
    induction n with
    | zero => intro l i h; exact h.resolve_left (Nat.not_lt_zero _)
    | succ n ih =>
      intro l i h
      apply ih
      rcases h with h | h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ List.mem_cons_self _ _)
      · exact Or.inr (List.mem_cons_of_mem _ h)
  exact key n [] i (Or.inl hi)
theorem checkAll_ok {n s p} (hs : 0 < s) (h : checkAll n s p = true) {i} (hi : i < n) : p i = true := by
  unfold checkAll at h
  have d := Nat.div_add_mod i s
  have l : i / s < n / s + 1 := by
    rw [Nat.div_lt_iff_lt_mul hs, Nat.succ_mul]
    have := Nat.div_add_mod n s; have := Nat.mod_lt n hs
    rw [Nat.mul_comm]; omega
  have := all_get h (i / s) (mem_range l)
  have := below_iff.1 this (i % s) (Nat.mod_lt _ hs)
  rw [d, Bool.or_eq_true, decide_eq_true_eq] at this
  exact this.resolve_left (by omega)

/-- Turning a corner number is what it should be, and turning back undoes it. -/
def cTurnOK : Bool := checkAll 44089920 44090 fun c => below 8 fun k =>
  let d := cTurn c k
  decide (d < 44089920) && d == rankC (fun i => rd CM (60 * k + img c i)) && cTurn d (back k) == c
def twOK : Bool := below 17496 fun i => decide (rd TW i < 2187)
def halfOK : Bool := below 48 fun m => below 60 fun l => rd EM (60 * m + l) / 2 == rd EM (60 * m + 2 * (l / 2)) / 2
def keepOK : Bool := below 8 fun m => (below 24 fun l => decide (rd CM (60 * m + l) < 24)) && below 18 fun l => decide (rd EM (60 * m + l) < 18)
end Megaminx.Two
