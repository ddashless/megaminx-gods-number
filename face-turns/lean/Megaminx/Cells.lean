import Megaminx.Elem
import Megaminx.Pair
/-! # Words up to turns of face 0 at the ends -/
namespace Megaminx.Two

theorem Same.refl (g) : Same g g := fun _ _ => ⟨rfl, rfl⟩
theorem Same.symm {g h} (a : Same g h) : Same h g := fun l hl => ⟨(a l hl).1.symm, (a l hl).2.symm⟩
theorem Same.trans {g h k} (a : Same g h) (b : Same h k) : Same g k := fun l hl => ⟨(a l hl).1.trans (b l hl).1, (a l hl).2.trans (b l hl).2⟩
theorem Same.app {g g' h h'} (hg : Below 12 g) (a : Same g g') (b : Same h h') : Same (g ++ h) (g' ++ h') := fun l hl => by
  have x := a l hl
  have e := b _ (goodE.follow_lt hg hl); have c := b _ (goodC.follow_lt hg hl)
  simp only [follow_append]
  rw [← x.1, ← x.2]; exact ⟨e.1, c.2⟩

theorem back_lt {m b} (h : m < 4 * b) : back m < 4 * b := by unfold back; omega
theorem invW_below {b w} (h : Below b w) : Below b (invW w) := by
  intro m hm
  unfold invW at hm
  rw [List.mem_reverse] at hm
  obtain ⟨k, a, rfl⟩ := List.mem_map.1 hm
  exact back_lt (h k a)
theorem invW_cons (m w) : invW (m :: w) = invW w ++ [back m] := by unfold invW; rw [List.map_cons, List.reverse_cons]
theorem invW_length (w) : (invW w).length = w.length := by unfold invW; rw [List.length_reverse, List.length_map]
theorem follow_invW {st M q N} (G : Good st M q N) : ∀ {w l}, Below 12 w → l < 60 → follow M (invW w) (follow M w l) = l
  | [], _, _, _ => rfl
  | m :: w, l, h, hl => by
    rw [invW_cons, follow_append]
    show rd M (60 * back m + follow M (invW w) (follow M w (rd M (60 * m + l)))) = l
    rw [follow_invW G h.tail (G.lt m l h.head hl), G.back m l h.head hl]
theorem same_inv {w} (h : Below 12 w) : Same (w ++ invW w) [] := fun l hl => by
  rw [follow_append, follow_append]; exact ⟨follow_invW goodE h hl, follow_invW goodC h hl⟩
/-- Cancel from the left. -/
theorem Same.cancel {g a b} (hg : Below 12 g) (h : Same (g ++ a) (g ++ b)) : Same a b := by
  have key : ∀ {st M q N} (G : Good st M q N), (∀ l, l < 60 → follow M (g ++ a) l = follow M (g ++ b) l) → ∀ l, l < 60 → follow M a l = follow M b l := by
    intro st M q N G e l hl
    -- `l` is the image of something under `g`
    have P : IsPerm 60 (follow M g) := ⟨fun x hx => G.follow_lt hg hx, fun x y hx hy q => G.follow_inj hg hx hy q⟩
    obtain ⟨x, a1, rfl⟩ := P.surj hl
    have := e x a1
    rwa [follow_append, follow_append] at this
  exact fun l hl => ⟨key goodE (fun l hl => (h l hl).1) l hl, key goodC (fun l hl => (h l hl).2) l hl⟩
/-- `a b = 1` gives `b a = 1`. -/
theorem same_rot {a b} (ha : Below 12 a) (hb : Below 12 b) (h : Same (a ++ b) []) : Same (b ++ a) [] := by
  apply Same.cancel ha
  rw [← List.append_assoc, List.append_nil]
  exact Same.app (ha.append hb) h (Same.refl a)
theorem same_inv' {w} (h : Below 12 w) : Same (invW w ++ w) [] := same_rot h (invW_below h) (same_inv h)
/-- `a b = 1` says that `b` undoes `a`. -/
theorem same_invW {a b} (ha : Below 12 a) (h : Same (a ++ b) []) : Same b (invW a) :=
  Same.cancel ha (h.trans (same_inv ha).symm)

theorem In.congr {g h} (hg : In g) (hh : Below 12 h) (s : Same g h) : In h :=
  ⟨⟨hh, fun l hl k => by rw [← (s l hl).1]; exact hg.st.edge l hl k, fun l hl k => by rw [← (s l hl).2]; exact hg.st.corner l hl k⟩,
    fun x hx => by rw [← (s (2 * x) (by omega)).1]; exact hg.unf x hx⟩
theorem In.nil : In [] := ⟨⟨Below.nil, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

theorem ref_turn : (below 8 fun m => below 18 fun l => rd refs (rd EM (60 * m + l)) == rd refs l) = true := by native_decide
/-- A reference side stays a reference side. -/
theorem In.ref {g} (h : In g) {l} (hl : l < 60) : rd refs (follow EM g l) = rd refs l := by
  have u := h.unf (l / 2) (by omega)
  by_cases c : l = 2 * (l / 2)
  · rw [← c] at u; exact u
  · have n : l = nxt 2 (2 * (l / 2)) := by unfold nxt; omega
    have f := goodE.follow_lt h.st.legal (l := 2 * (l / 2)) (by omega)
    rw [show follow EM g l = nxt 2 (follow EM g (2 * (l / 2))) by conv => lhs; rw [n]
                                                                  exact goodE.follow_nxt h.st.legal (by omega)]
    rw [ref_nxt f, u, ← ref_nxt (by omega), ← n]
theorem In.app {g h} (hg : In g) (hh : In h) : In (g ++ h) :=
  ⟨⟨hg.st.legal.append hh.st.legal, fun l hl k => by rw [follow_append, hg.st.edge l hl k]; exact hh.st.edge l hl k,
      fun l hl k => by rw [follow_append, hg.st.corner l hl k]; exact hh.st.corner l hl k⟩,
    fun x hx => by rw [follow_append, hh.ref (goodE.follow_lt hg.st.legal (by omega))]; exact hg.unf x hx⟩
theorem In.turn {m} (h : m < 8) : In [m] := by
  have c := small_counts
  have b : Below 2 [m] := fun x hx => by rw [List.mem_singleton.1 hx]; omega
  have s : State 2 [m] := State.append (g := []) (by decide) In.nil.st b
  refine ⟨s, fun x hx => ?_⟩
  by_cases l : 2 * x < 18
  · have := below_iff.1 (below_iff.1 ref_turn m h) (2 * x) l
    exact (beq_iff_eq _ _).1 this
  · rw [s.edge (2 * x) (by omega) (by omega)]
theorem In.word : ∀ {w}, Below 2 w → In w
  | [], _ => In.nil
  | m :: w, h => In.app (g := [m]) (In.turn (by have := h.head; omega)) (In.word h.tail)
theorem In.inv {g} (h : In g) : In (invW g) := by
  have b := h.st.legal
  have key : ∀ {st M q N}, (G : Good st M q N) → ∀ l, l < 60 → follow M g l = l → follow M (invW g) l = l := by
    intro st M q N G l hl e
    have := follow_invW G b hl
    rwa [e] at this
  refine ⟨⟨invW_below b, fun l hl k => key goodE l hl (h.st.edge l hl k), fun l hl k => key goodC l hl (h.st.corner l hl k)⟩, fun x hx => ?_⟩
  have P : IsPerm 60 (follow EM g) := ⟨fun x hx => goodE.follow_lt b hx, fun x y hx hy q => goodE.follow_inj b hx hy q⟩
  obtain ⟨y, a, e⟩ := P.surj (show 2 * x < 60 by omega)
  have := follow_invW goodE b a
  rw [e] at this
  rw [this, ← h.ref a, e]

/-! ## Symmetries -/
def symOK (S : Sym) : Bool :=
  (below 48 fun m => decide (rd S.t m < 48) && below 60 fun l =>
    rd EM (60 * rd S.t m + rd S.e l) == rd S.e (rd EM (60 * m + l)) && rd CM (60 * rd S.t m + rd S.c l) == rd S.c (rd CM (60 * m + l))) &&
  (below 60 fun l => decide (rd S.e l < 60) && decide (rd S.c l < 60) && rd S.e (rd S.e l) == l && rd S.c (rd S.c l) == l &&
    (decide (l < 18) || decide (18 ≤ rd S.e l)) && (decide (l < 24) || decide (24 ≤ rd S.c l)) && rd S.e l / 2 == rd S.e (2 * (l / 2)) / 2) &&
  ((below 18 fun l => rd refs (rd S.e l) == rd refs l) || (below 18 fun l => rd refs (rd S.e l) == 1 - rd refs l)) &&
  (below 8 fun m => decide (rd S.t m < 8))
theorem mir_ok : symOK mir = true := by native_decide
theorem swp_ok : symOK swp = true := by native_decide
theorem mir_face : (below 4 fun m => decide (rd mir.t m < 4)) = true := by native_decide
theorem swp_face : (below 4 fun m => decide (4 ≤ rd swp.t m) && decide (rd swp.t (4 + m) < 4)) = true := by native_decide

def onW (S : Sym) (w : List Nat) : List Nat := w.map (rd S.t)
structure IsSym (S : Sym) : Prop where
  t : ∀ m, m < 48 → rd S.t m < 48
  t2 : ∀ m, m < 8 → rd S.t m < 8
  e : ∀ m l, m < 48 → l < 60 → rd EM (60 * rd S.t m + rd S.e l) = rd S.e (rd EM (60 * m + l))
  c : ∀ m l, m < 48 → l < 60 → rd CM (60 * rd S.t m + rd S.c l) = rd S.c (rd CM (60 * m + l))
  el : ∀ l, l < 60 → rd S.e l < 60
  cl : ∀ l, l < 60 → rd S.c l < 60
  ee : ∀ l, l < 60 → rd S.e (rd S.e l) = l
  cc : ∀ l, l < 60 → rd S.c (rd S.c l) = l
  e18 : ∀ l, l < 60 → 18 ≤ l → 18 ≤ rd S.e l
  c24 : ∀ l, l < 60 → 24 ≤ l → 24 ≤ rd S.c l
  ep : ∀ l, l < 60 → rd S.e l / 2 = rd S.e (2 * (l / 2)) / 2
  r : (∀ l, l < 18 → rd refs (rd S.e l) = rd refs l) ∨ (∀ l, l < 18 → rd refs (rd S.e l) = 1 - rd refs l)
theorem isSym {S} (h : symOK S = true) : IsSym S := by
  simp only [symOK, Bool.and_eq_true, below_iff, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun m a => (h1 m a).1, h4, fun m l a b => ((h1 m a).2 l b).1, fun m l a b => ((h1 m a).2 l b).2,
    fun l a => (h2 l a).1.1.1.1.1.1, fun l a => (h2 l a).1.1.1.1.1.2, fun l a => (h2 l a).1.1.1.1.2, fun l a => (h2 l a).1.1.1.2,
    fun l a k => (h2 l a).1.1.2.resolve_left (by omega), fun l a k => (h2 l a).1.2.resolve_left (by omega), fun l a => (h2 l a).2, h3⟩

theorem follow_cons (M : Array Nat) (m w l) : follow M (m :: w) l = follow M w (rd M (60 * m + l)) := by rw [follow]
section
variable {S : Sym} (H : IsSym S)
theorem IsSym.below {w} (h : Below 12 w) : Below 12 (onW S w) := fun m hm => by
  obtain ⟨k, a, rfl⟩ := List.mem_map.1 hm; exact H.t k (h k a)
theorem IsSym.below2 {w} (h : Below 2 w) : Below 2 (onW S w) := fun m hm => by
  obtain ⟨k, a, rfl⟩ := List.mem_map.1 hm; exact H.t2 k (h k a)
theorem IsSym.edge {w l} (h : Below 12 w) (hl : l < 60) : follow EM (onW S w) (rd S.e l) = rd S.e (follow EM w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons m w ih =>
    rw [show onW S (m :: w) = rd S.t m :: onW S w from List.map_cons _ _ _, follow_cons, follow_cons, H.e m l h.head hl]; exact ih h.tail (goodE.lt m l h.head hl)
theorem IsSym.corner {w l} (h : Below 12 w) (hl : l < 60) : follow CM (onW S w) (rd S.c l) = rd S.c (follow CM w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons m w ih =>
    rw [show onW S (m :: w) = rd S.t m :: onW S w from List.map_cons _ _ _, follow_cons, follow_cons, H.c m l h.head hl]; exact ih h.tail (goodC.lt m l h.head hl)
theorem IsSym.edge' {w l} (h : Below 12 w) (hl : l < 60) : follow EM (onW S w) l = rd S.e (follow EM w (rd S.e l)) := by
  rw [← H.edge h (H.el l hl), H.ee l hl]
theorem IsSym.corner' {w l} (h : Below 12 w) (hl : l < 60) : follow CM (onW S w) l = rd S.c (follow CM w (rd S.c l)) := by
  rw [← H.corner h (H.cl l hl), H.cc l hl]
theorem IsSym.same {g h} (hg : Below 12 g) (hh : Below 12 h) (s : Same g h) : Same (onW S g) (onW S h) := fun l hl => by
  rw [H.edge' hg hl, H.edge' hh hl, H.corner' hg hl, H.corner' hh hl, (s _ (H.el l hl)).1, (s _ (H.cl l hl)).2]; exact ⟨rfl, rfl⟩
theorem onW_append (S : Sym) (a b) : onW S (a ++ b) = onW S a ++ onW S b := List.map_append _ _ _
theorem IsSym.twice {g} (hg : Below 12 g) : Same (onW S (onW S g)) g := fun l hl => by
  have b := H.below hg
  rw [H.edge' b hl, H.edge' hg (H.el l hl), H.corner' b hl, H.corner' hg (H.cl l hl), H.ee l hl, H.cc l hl,
    H.ee _ (goodE.follow_lt hg hl), H.cc _ (goodC.follow_lt hg hl)]; exact ⟨rfl, rfl⟩
theorem IsSym.isIn {g} (h : In g) : In (onW S g) := by
  have c := small_counts
  have b := h.st.legal
  have ed : Fixed EM 2 nEdge 2 (onW S g) := fun l hl k => by
    rw [H.edge' b hl, h.st.edge _ (H.el l hl) (by have := H.e18 l hl (by omega); omega), H.ee l hl]
  refine ⟨⟨H.below b, ed, fun l hl k => ?_⟩, fun x hx => ?_⟩
  · rw [H.corner' b hl, h.st.corner _ (H.cl l hl) (by have := H.c24 l hl (by omega); omega), H.cc l hl]
  · by_cases l : 2 * x < 18
    · have a := H.el (2 * x) (by omega)
      have s : rd S.e (2 * x) < 18 := by
        apply Classical.byContradiction; intro n
        have := H.e18 _ a (by omega); rw [H.ee _ (by omega)] at this; omega
      have f := goodE.fixed_lt b h.st.edge (l := rd S.e (2 * x)) (by omega) a
      have rf := h.ref a
      rw [H.edge' b (by omega)]
      rcases H.r with r | r
      · rw [r _ (by omega), rf, r _ l]
      · have := r _ l; have q := ref_lt (l := 2 * x) (by omega)
        rw [r _ (by omega), rf, this]; omega
    · rw [ed (2 * x) (by omega) (by omega)]
end
end Megaminx.Two
