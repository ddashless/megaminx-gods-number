import Megaminx.Join
/-! # Second stages without flips -/
namespace Megaminx

section
variable {S : Stage} (H : StageOK S)
theorem StageOK.lt_div {q x y : Nat} (hq : 0 < q) (h : x / q = y / q) (hx : x % q = y % q) : x = y := by
  rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, h, hx]

theorem same_edge {g x y} (h : Below 12 g) (hx : 2 * x < 60) (hy : 2 * y < 60) (e : follow EM g (2 * x) / 2 = follow EM g (2 * y) / 2) : x = y := by
  have p := goodE.follow_nxt h hx
  have two : ∀ {x}, nxt 2 (2 * x) = 2 * x + 1 := by intro x; unfold nxt; omega
  rw [two] at p
  have : follow EM g (2 * y) = follow EM g (2 * x) ∨ follow EM g (2 * y) = nxt 2 (follow EM g (2 * x)) := by unfold nxt; omega
  rcases this with q | q
  · have := goodE.follow_inj h hy hx q; omega
  · have := goodE.follow_inj h hy (by omega) (q.trans p.symm); omega

theorem plain_model (k : S.kC = 1 ∨ S.kC = 2) (two : 2 ≤ nCorner S.a) (pos : 0 < S.nE) : Model (plain S) (xE S) where
  a := H.a
  nC := H.nC
  two := two
  n1 := by
    show (if S.kC = 2 then S.nC else 1) = if (S.kC == 2) = true then S.nC else 1
    rcases k with k | k <;> rw [k] <;> rfl
  lt g h := idx_lt (H.digitE h)
  ok g h := by
    have := H.kE; have := H.e; have := goodE.le _ H.a
    apply distinct_idx (H.digitE h)
    · intro i j hi hj e
      have := same_edge h.legal (x := nEdge S.b + i) (y := nEdge S.b + j) (by omega) (by omega) e
      omega
    · intro j _; rfl
  row f g h hg _ e := by
    have := H.kE; have := H.e; have := goodE.le _ H.a
    show moveE f S.nE S.kE (xE S g) = _
    unfold xE
    rw [moveE_idx (H.digitE hg)]
    exact idx_congr fun j hj => e _ (by omega)
  act f r _ := by
    show moveE (rd (Array.ofFn (n := S.nE) fun i => f i)) S.nE S.kE r = moveE f S.nE S.kE r
    exact moveE_congr pos (fun l hl => rd_ofFn hl) _ _

theorem plain_home (k : S.kC = 1 ∨ S.kC = 2) (two : 2 ≤ nCorner S.a) {g} (h : State S.a g) (hh : Home (plain S) (xE S) g) : State S.b g := by
  obtain ⟨h1, h2, h3⟩ := hh
  have kC := H.kC
  have h2 : follow CM g (3 * nCorner S.a - 3) = 3 * nCorner S.a - 3 := h2
  refine ⟨h.legal, H.edge_of_home h h1, H.corner_home h fun j hj => ?_⟩
  by_cases last : j + 1 = S.kC
  · rw [show 3 * (nCorner S.b + j) = 3 * nCorner S.a - 3 by omega]; exact h2
  · have k2 : S.kC = 2 := by omega
    have t : (plain S).two = true := by show (S.kC == 2) = true; rw [k2]; rfl
    have h3 := h3 t
    unfold k1 at h3
    rw [if_pos t] at h3
    rw [show 3 * (nCorner S.b + j) = 3 * nCorner S.a - 6 by omega]; exact h3
end
end Megaminx
