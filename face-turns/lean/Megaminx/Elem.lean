import Megaminx.Index
/-! # Numbering the positions of two faces -/
namespace Megaminx.Two
set_option compiler.extract_closed false

theorem every_ok {n ok P f} : ∀ {k j}, every n ok P k (digs f j) = true → (∀ i, i < j + k → f i < n) → (∀ i, i < j + k → ok (digs f (i + 1)) = true) → P (digs f (j + k)) = true
  | 0, _, h, _, _ => h
  | k + 1, j, h, a, b => by
    have := below_iff.1 h (f j) (a j (by omega))
    rw [Bool.or_eq_true, Bool.not_eq_true'] at this
    have := this.resolve_left (fun c => by have := b j (by omega); rw [show digs f (j + 1) = f j :: digs f j from rfl, c] at this; exact absurd this (by decide))
    have := every_ok (k := k) (j := j + 1) this (fun i hi => a i (by omega)) (fun i hi => b i (by omega))
    rwa [show j + (k + 1) = j + 1 + k by omega]
theorem at_digs {f} : ∀ {k i}, i < k → at' (digs f k) k i = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    unfold at'
    by_cases c : i = k
    · subst c; rw [show i + 1 - 1 - i = 0 by omega]; rfl
    · rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega]
      exact at_digs (f := f) (k := k) (i := i) (by omega)
theorem mem_digs {f x} : ∀ {k}, x ∈ digs f k → ∃ i, i < k ∧ f i = x
  | 0, h => absurd h (List.not_mem_nil _)
  | k + 1, h => by
    rcases List.mem_cons.1 h with h | h
    · exact ⟨k, by omega, h.symm⟩
    · obtain ⟨i, a, b⟩ := mem_digs h; exact ⟨i, by omega, b⟩
theorem newHead_digs {n f} (h : IsPerm n f) {i} (hi : i < n) : newHead (digs f (i + 1)) = true := by
  show (!(digs f i).contains (f i)) = true
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.2
  intro c
  have c := List.elem_iff.1 c
  obtain ⟨j, a, b⟩ := mem_digs c
  have := h.inj j i (by omega) hi b; omega

/-! ## Even arrangements of `n` pieces -/

theorem rank9 : rankOK 9 181440 V9 rankE = true := by native_decide
theorem rank8 : rankOK 8 20160 V8 rankP = true := by native_decide

theorem inv_eq {n f g} (h : ∀ x, x < n → f x = g x) (e : inv n f % 2 = 0) : inv n g % 2 = 0 := by rw [← inv_congr h]; exact e
theorem rank_ok {n cnt V R f} (hR : ∀ f g : Nat → Nat, (∀ i, i < n → f i = g i) → R f = R g) (ok : rankOK n cnt V R = true) (h : IsPerm n f) (e : inv n f % 2 = 0) :
    R f < cnt ∧ ∀ i, i < n → rd V (n * R f + i) = f i := by
  have := every_ok (f := f) (k := n) (j := 0) ok (fun i hi => h.lt i (by omega)) (fun i hi => newHead_digs h (by omega))
  rw [Nat.zero_add] at this
  have at_ : ∀ i, i < n → at' (digs f n) n i = f i := fun i hi => at_digs hi
  dsimp only at this
  rw [hR _ f at_] at this
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq, below_iff, beq_iff_eq] at this
  have := this.resolve_left (fun c => c (inv_eq (fun x hx => (at_ x hx).symm) e))
  exact ⟨this.1, fun i hi => (this.2 i hi).trans (at_ i hi)⟩

theorem rankE_congr (f g : Nat → Nat) (h : ∀ i, i < 9 → f i = g i) : rankE f = rankE g := by
  unfold rankE key; rw [h 6 (by decide), idx_congr fun j hj => h j (by omega)]
theorem rankP_congr (f g : Nat → Nat) (h : ∀ i, i < 8 → f i = g i) : rankP f = rankP g := by
  unfold rankP key; rw [idx_congr fun j hj => h j (by omega)]

/-! ## Twists, listed by place -/
theorem rank3 : every 3 (fun _ => true) (fun l => let w := at' l 8; sum 8 w % 3 != 0 || (decide (rankW w < 2187) && below 8 fun i => rd V3 (8 * rankW w + i) == w i)) 8 [] = true := by
  native_decide
theorem rankW_ok {w} (h : ∀ i, i < 8 → w i < 3) (e : sum 8 w % 3 = 0) : rankW w < 2187 ∧ ∀ i, i < 8 → rd V3 (8 * rankW w + i) = w i := by
  have := every_ok (f := w) (k := 8) (j := 0) rank3 (fun i hi => h i (by omega)) (fun _ _ => rfl)
  have at_ : ∀ i, i < 8 → at' (digs w 8) 8 i = w i := fun i hi => at_digs hi
  rw [Nat.zero_add] at this
  dsimp only at this
  rw [show rankW (at' (digs w 8) 8) = rankW w from idx_congr fun j hj => at_ j (by omega), sum_congr at_] at this
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq, below_iff, beq_iff_eq] at this
  have := this.resolve_left (fun c => c e)
  exact ⟨this.1, fun i hi => (this.2 i hi).trans (at_ i hi)⟩

theorem twAt_eq {f} (inj : ∀ i j, i < 8 → j < 8 → f i / 3 = f j / 3 → i = j) {i} (hi : i < 8) : twAt f (f i / 3) = f i % 3 := by
  have : ∀ n, i < n → n ≤ 8 → loop (fun j a => if f j / 3 = f i / 3 then f j % 3 else a) n 0 = f i % 3 := by
    intro n
    induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro h h8
      unfold loop
      split
      · next c => rw [inj n i (by omega) hi c]
      · next c => exact ih (by rcases Nat.lt_succ_iff_lt_or_eq.1 h with a | a; exact a; exact absurd (by rw [a]) c) (by omega)
  exact this 8 hi (Nat.le_refl _)

/-! ## Numbers of positions -/

/-- Only pieces of the faces 0 and 1 are away from home, and no edge is flipped. -/
structure In (g : List Nat) : Prop where
  st : State 2 g
  unf : Unflipped g
def EdgeIs (g : List Nat) (e : Nat) : Prop := e < 181440 ∧ ∀ i, i < 9 → rd V9 (9 * e + i) = follow EM g (2 * i) / 2
def CornerIs (g : List Nat) (c : Nat) : Prop := c < 44089920 ∧ ∀ i, i < 8 → img c i = follow CM g (3 * i)
theorem In.edge_perm {g} (h : In g) : IsPerm 9 fun i => follow EM g (2 * i) / 2 := by
  have c := small_counts
  refine ⟨fun x hx => ?_, fun x y hx hy e => same_edge h.st.legal (by omega) (by omega) e⟩
  have := goodE.fixed_lt h.st.legal h.st.edge (l := 2 * x) (by omega) (by omega)
  omega
theorem In.corner_perm {g} (h : In g) : IsPerm 8 fun i => follow CM g (3 * i) / 3 := by
  have c := small_counts
  refine ⟨fun x hx => ?_, fun x y hx hy e => same_corner h.st.legal (by omega) (by omega) e⟩
  have := goodC.fixed_lt h.st.legal h.st.corner (l := 3 * x) (by omega) (by omega)
  omega

theorem edge_rank {g f} (h : In g) (e : ∀ i, i < 9 → f i = follow EM g (2 * i) / 2) : EdgeIs g (rankE f) := by
  have c := small_counts
  have P := h.edge_perm
  have ev : inv 9 (fun i => follow EM g (2 * i) / 2) % 2 = 0 := by
    rw [← inv_restrict (fun x hx => P.lt x hx) 21 (fun x a b => by rw [h.st.edge (2 * x) (by omega) (by omega)]; omega)]
    exact even_edges h.st.legal
  rw [rankE_congr f _ e]
  exact rank_ok rankE_congr rank9 P ev
theorem corner_rank {g f} (h : In g) (e : ∀ i, i < 8 → f i = follow CM g (3 * i)) : CornerIs g (rankC f) := by
  have c := small_counts
  have P := h.corner_perm
  have ev : inv 8 (fun i => follow CM g (3 * i) / 3) % 2 = 0 := by
    rw [← inv_restrict (fun x hx => P.lt x hx) 12 (fun x a b => by rw [h.st.corner (3 * x) (by omega) (by omega)]; omega)]
    exact even_corners h.st.legal
  have r := rank_ok rankP_congr rank8 P ev
  have tw : ∀ i, i < 8 → twAt f (follow CM g (3 * i) / 3) = follow CM g (3 * i) % 3 := fun i hi => by
    rw [← e i hi]; exact twAt_eq (fun i j a b q => P.inj i j a b (by rw [e i a, e j b] at q; exact q)) hi
  have sm : sum 8 (twAt f) % 3 = 0 := by
    rw [← sum_perm (twAt f) P, sum_congr tw]
    have a := twist_word h.st.legal
    have z : ∀ n, n ≤ 12 → sum (8 + n) (fun x => follow CM g (3 * x)) % 3 = sum 8 (fun x => follow CM g (3 * x)) % 3 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        show (sum (8 + n) _ + follow CM g (3 * (8 + n))) % 3 = _
        rw [h.st.corner (3 * (8 + n)) (by omega) (by omega)]
        have := ih (by omega); omega
    rw [z 12 (Nat.le_refl _)] at a
    rw [← a]
    exact sum_mod3 fun x _ => Nat.mod_mod _ _
  have lt : ∀ s, s < 8 → twAt f s < 3 := fun s hs => by
    obtain ⟨i, a, b⟩ := P.surj hs
    rw [← b, tw i a]; exact Nat.mod_lt _ (by decide)
  have w := rankW_ok lt sm
  have k : rankP (fun i => f i / 3) = rankP fun i => follow CM g (3 * i) / 3 := rankP_congr _ _ fun i hi => by rw [e i hi]
  have rC : rankC f = rankP (fun i => f i / 3) * 2187 + rankW (twAt f) := by
    unfold rankC
    dsimp only
    have rA : ∀ i, i < 8 → rd (Array.ofFn (n := 8) fun i => f i) i = f i := fun i hi => rd_ofFn hi
    generalize (Array.ofFn (n := 8) fun i => f i) = A at rA
    rw [rankP_congr (fun i => rd A i / 3) (fun i => f i / 3) (fun i hi => by dsimp only; rw [rA i hi])]
    refine congrArg (rankP (fun i => f i / 3) * 2187 + ·) ?_
    rw [sum_congr (g := fun i => (fun s => twAt f s * rd p3 s) (follow CM g (3 * i) / 3)) (fun i hi => by
      dsimp only; rw [rA i hi, tw i hi, e i hi]), sum_perm (fun s => twAt f s * rd p3 s) P]
    have q : rd p3 0 = 729 ∧ rd p3 1 = 243 ∧ rd p3 2 = 81 ∧ rd p3 3 = 27 ∧ rd p3 4 = 9 ∧ rd p3 5 = 3 ∧ rd p3 6 = 1 ∧ rd p3 7 = 0 := by decide
    simp only [sum, rankW, idx, q]
    omega
  have d1 : rankC f / 2187 = rankP fun i => follow CM g (3 * i) / 3 := by rw [rC, k]; omega
  have d2 : rankC f % 2187 = rankW (twAt f) := by rw [rC]; omega
  refine ⟨by rw [rC, k]; have := r.1; omega, fun i hi => ?_⟩
  unfold img
  rw [d1, d2, r.2 i hi]
  show 3 * (follow CM g (3 * i) / 3) + rd V3 (8 * rankW (twAt f) + follow CM g (3 * i) / 3) = _
  rw [w.2 _ (P.lt i hi), tw i hi]; omega

theorem In.edge {g} (h : In g) : ∃ e, EdgeIs g e := ⟨_, edge_rank h fun _ _ => rfl⟩
theorem In.corner {g} (h : In g) : ∃ c, CornerIs g c := ⟨_, corner_rank h fun _ _ => rfl⟩

/-- Two words that do the same. -/
def Same (g h : List Nat) : Prop := ∀ l, l < 60 → follow EM g l = follow EM h l ∧ follow CM g l = follow CM h l

theorem corner_facelet {g c} (h : In g) (hc : CornerIs g c) {i t} (hi : i < 8) (ht : t < 3) :
    follow CM g (3 * i + t) = 3 * (img c i / 3) + (img c i % 3 + t) % 3 := by
  have p := goodC.follow_nxt h.st.legal (l := 3 * i) (by omega)
  have p' := goodC.follow_nxt h.st.legal (l := 3 * i + 1) (by omega)
  rw [show nxt 3 (3 * i) = 3 * i + 1 by unfold nxt; omega] at p
  rw [show nxt 3 (3 * i + 1) = 3 * i + 2 by unfold nxt; omega, p] at p'
  rw [hc.2 i hi]
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [Nat.add_zero]; omega
  · rw [p]; unfold nxt; omega
  · rw [p']; unfold nxt; omega
theorem edge_facelet {g e} (h : In g) (he : EdgeIs g e) {l} (hl : l < 18) : follow EM g l / 2 = rd V9 (9 * e + l / 2) ∧ rd refs (follow EM g l) = rd refs l := by
  have u := h.unf (l / 2) (by omega)
  rw [he.2 _ (by omega)]
  by_cases c : l = 2 * (l / 2)
  · rw [← c] at u ⊢; exact ⟨rfl, u⟩
  · have n : l = nxt 2 (2 * (l / 2)) := by unfold nxt; omega
    have f := goodE.follow_lt h.st.legal (l := 2 * (l / 2)) (by omega)
    rw [show follow EM g l = nxt 2 (follow EM g (2 * (l / 2))) by conv => lhs; rw [n]
                                                                  exact goodE.follow_nxt h.st.legal (by omega)]
    refine ⟨by unfold nxt; omega, ?_⟩
    rw [ref_nxt f, u, ← ref_nxt (by omega), ← n]
theorem same_of {g h c e} (hg : In g) (hh : In h) (c1 : CornerIs g c) (c2 : CornerIs h c) (e1 : EdgeIs g e) (e2 : EdgeIs h e) : Same g h := by
  have k := small_counts
  intro l hl
  constructor
  · by_cases a : l < 18
    · have x := edge_facelet hg e1 a; have y := edge_facelet hh e2 a
      have q : follow EM g l / 2 = follow EM h l / 2 := x.1.trans y.1.symm
      have r : rd refs (follow EM g l) = rd refs (follow EM h l) := x.2.trans y.2.symm
      have b := goodE.follow_lt hg.st.legal hl; have d := goodE.follow_lt hh.st.legal hl
      apply Classical.byContradiction; intro ne
      have : follow EM h l = nxt 2 (follow EM g l) := by unfold nxt; omega
      rw [this, ref_nxt b] at r
      have := ref_lt b; omega
    · rw [hg.st.edge l hl (by omega), hh.st.edge l hl (by omega)]
  · by_cases a : l < 24
    · have := corner_facelet hg c1 (i := l / 3) (t := l % 3) (by omega) (by omega)
      have := corner_facelet hh c2 (i := l / 3) (t := l % 3) (by omega) (by omega)
      rw [show 3 * (l / 3) + l % 3 = l by omega] at *
      omega
    · rw [hg.st.corner l hl (by omega), hh.st.corner l hl (by omega)]
end Megaminx.Two
