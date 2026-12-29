import Megaminx.Run
/-! # Adding up the steps -/
namespace Megaminx

/-- Every position made by turning the faces `F` can be solved in at most `n` turns of any faces. -/
def Target : Prop := SolvableWithin all all 102

def numOf (t : Turn) : Nat := 4 * t.1 + (t.2 - 1)
theorem all_lt {f} (h : f ∈ all) : f < 12 := by
  have : ∀ f, f ∈ all → f < 12 := by decide
  exact this f h
theorem lt_all {f} (h : f < 12) : f ∈ all := by
  have : ∀ f, f < 12 → f ∈ all := by decide
  exact this f h
theorem turnOf_numOf {t : Turn} (h : 1 ≤ t.2 ∧ t.2 < 5) : turnOf (numOf t) = t := by
  obtain ⟨f, k⟩ := t
  unfold turnOf numOf
  simp only at h ⊢
  congr 1 <;> omega
/-- Turn numbers instead of pairs. -/
theorem words {g} (h : On all g) : Below 12 (g.map numOf) ∧ (g.map numOf).map turnOf = g := by
  constructor
  · intro m hm
    obtain ⟨t, a, rfl⟩ := List.mem_map.1 hm
    have := h t a; have := all_lt this.1
    unfold numOf; omega
  · induction g with
    | nil => rfl
    | cons t g ih =>
      simp only [List.map_cons]
      rw [turnOf_numOf (h t (List.mem_cons_self _ _)).2, ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
theorem on_all {w} (h : Below 12 w) : On all (w.map turnOf) := by
  intro t ht
  obtain ⟨m, a, rfl⟩ := List.mem_map.1 ht
  have := h m a
  unfold turnOf
  exact ⟨lt_all (by dsimp only; omega), by dsimp only; omega⟩

/-- Stickers and facelets. -/
theorem go_follow {st M q N} (G : Good st M q N) {w l} (hw : Below 12 w) (hl : l < 60) : go (w.map turnOf) (rd st l) = rd st (follow M w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons m w ih =>
    show go (w.map turnOf) (spin (turnOf m).1 (turnOf m).2 (rd st l)) = _
    rw [G.st m l hw.head hl, ih hw.tail (G.lt m l hw.head hl)]; rfl
theorem stickers : (below 60 fun p => below 60 fun _ => true) = true ∧
    (below 60 fun p => rd cornerSt (find cornerSt p) == p && decide (find cornerSt p < 60) &&
      rd edgeSt (find edgeSt (60 + p)) == 60 + p && decide (find edgeSt (60 + p) < 60)) = true := by native_decide

theorem solves_of {g s} (hg : On all g) (hs : Below 12 s) (E : ∀ l, l < 60 → follow EM (g.map numOf ++ s) l = l)
    (C : ∀ l, l < 60 → follow CM (g.map numOf ++ s) l = l) : Solves g (s.map turnOf) := by
  have ap : ∀ (u v : List Turn) p, go (u ++ v) p = go v (go u p) := by
    intro u v p
    induction u generalizing p with
    | nil => rfl
    | cons m u ih => exact ih _
  intro p hp
  obtain ⟨w1, w2⟩ := words hg
  rw [← ap]
  conv => lhs; rw [← w2, ← List.map_append]
  have S := below_iff.1 stickers.2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at S
  by_cases c : p < 60
  · have s := S p c
    rw [← s.1.1.1, go_follow goodC (w1.append hs) s.1.1.2, C _ s.1.1.2]
  · have s := S (p - 60) (by omega)
    rw [show 60 + (p - 60) = p by omega] at s
    rw [← s.1.2, go_follow goodE (w1.append hs) s.2, E _ s.2]

theorem counts : nEdge 8 = 25 ∧ nCorner 8 = 18 ∧ nEdge 9 = 27 ∧ nCorner 9 = 19 ∧ nEdge 7 = 23 ∧ nCorner 7 = 17 ∧ nEdge 6 = 20 ∧ nCorner 6 = 15 ∧
    nEdge 5 = 18 ∧ nCorner 5 = 14 ∧ nEdge 4 = 15 ∧ nCorner 4 = 12 ∧ nEdge 0 = 0 ∧ nCorner 0 = 0 := by native_decide
theorem stage_of {a b} (ha : a < 13) (h : b ≤ a) (e : 1 ≤ nEdge b ∧ nEdge b ≤ nEdge a) (c : 1 ≤ nCorner b ∧ nCorner b ≤ nCorner a) : StageOK (mkStage a b) :=
  ⟨rfl, ha, h, e, c⟩

/-- The two-face step: positions of two faces without flips, solved in at most `n` turns. -/
def TwoFaces (n : Nat) : Prop := ∀ g, State 2 g → Unflipped g → ∃ v, Below 12 v ∧ v.length ≤ n ∧ State 0 (g ++ v)

theorem bound {n T1 T2 T3 T4 m1 m2 m3 m4 l1 l2 l3 l4 K1 K2 K3 K4 : Nat} (k1 : 0 < K1) (k2 : 0 < K2) (k3 : 0 < K3) (k4 : 0 < K4)
    (h1 : ∀ k, k < K1 → search (mkStage 12 9) (plain (mkStage 9 8)) T1 m1 l1 K1 k = true)
    (h2 : ∀ k, k < K2 → search (mkStage 8 7) (plain (mkStage 7 6)) T2 m2 l2 K2 k = true)
    (h3 : ∀ k, k < K3 → search (mkStage 6 5) (plain (mkStage 5 4)) T3 m3 l3 K3 k = true)
    (h4 : ∀ k, k < K4 → search (mkStage 4 3) flipSpace T4 m4 l4 K4 k = true)
    (h5 : TwoFaces n) : SolvableWithin all all (T1 + T2 + T3 + T4 + n) := by
  intro g hg
  obtain ⟨w1, w2⟩ := words hg
  have c := counts; have c' := small_counts
  have kC : ∀ a b, (mkStage a b).kC = nCorner a - nCorner b := fun _ _ => rfl
  have s0 : State 12 (g.map numOf) := ⟨w1, fun l hl k => by omega, fun l hl k => by omega⟩
  obtain ⟨v1, a1, b1, s1⟩ := plain_search (stage_of (a := 12) (b := 9) (by decide) (by decide) (by omega) (by omega)) (stage_of (a := 9) (b := 8) (by decide) (by decide) (by omega) (by omega))
    (by rw [kC]; omega) (by omega) k1 h1 s0
  obtain ⟨v2, a2, b2, s2⟩ := plain_search (stage_of (a := 8) (b := 7) (by decide) (by decide) (by omega) (by omega)) (stage_of (a := 7) (b := 6) (by decide) (by decide) (by omega) (by omega))
    (by rw [kC]; omega) (by omega) k2 h2 s1
  obtain ⟨v3, a3, b3, s3⟩ := plain_search (stage_of (a := 6) (b := 5) (by decide) (by decide) (by omega) (by omega)) (stage_of (a := 5) (b := 4) (by decide) (by decide) (by omega) (by omega))
    (by rw [kC]; omega) (by omega) k3 h3 s2
  obtain ⟨v4, a4, b4, s4, f4⟩ := flip_search (stage_of (a := 4) (b := 3) (by decide) (by decide) (by omega) (by omega)) k4 h4 s3
  obtain ⟨v5, a5, b5, s5⟩ := h5 _ s4 f4
  have hv : Below 12 (v1 ++ (v2 ++ (v3 ++ (v4 ++ v5)))) :=
    a1.append ((a2.mono (by decide)).append ((a3.mono (by decide)).append ((a4.mono (by decide)).append a5)))
  refine ⟨(v1 ++ (v2 ++ (v3 ++ (v4 ++ v5)))).map turnOf, on_all hv, by rw [List.length_map]; simp only [List.length_append]; omega, ?_⟩
  simp only [List.append_assoc] at s5
  exact solves_of hg hv (fun l hl => s5.edge l hl (by omega)) (fun l hl => s5.corner l hl (by omega))
end Megaminx
