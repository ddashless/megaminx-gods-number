import Megaminx.Meaning
/-! # Two faces: what a marked bit says -/
namespace Megaminx.Two

/-! ## Turns of one face -/
def sameB (g h : List Nat) : Bool := below 60 fun l => follow EM g l == follow EM h l && follow CM g l == follow CM h l
theorem same_of_check {g h} (c : sameB g h = true) : Same g h := fun l hl => by
  have := below_iff.1 c l hl; rwa [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
theorem pw_mod (a) : pw (a % 5) = pw a := by unfold pw; rw [Nat.mod_mod]
theorem pwB_mod (a) : pwB (a % 5) = pwB a := by unfold pwB; rw [Nat.mod_mod]
theorem pw_congr {a b} (h : a % 5 = b % 5) : pw a = pw b := by rw [← pw_mod a, h, pw_mod]
theorem pwB_congr {a b} (h : a % 5 = b % 5) : pwB a = pwB b := by rw [← pwB_mod a, h, pwB_mod]
theorem pw_run : (below 5 fun a => (below 5 fun b => sameB (pw a ++ pw b) (pw (a + b)) && sameB (pwB a ++ pwB b) (pwB (a + b))) &&
    invW (pw a) == pw (4 * a) && invW (pwB a) == pwB (4 * a) && onW mir (pw a) == pw (4 * a) && onW swp (pw a) == pwB (4 * a) && onW swp (pwB a) == pw (4 * a)) = true := by native_decide
theorem pw_facts (a : Nat) : (∀ b, Same (pw a ++ pw b) (pw (a + b)) ∧ Same (pwB a ++ pwB b) (pwB (a + b))) ∧ invW (pw a) = pw (4 * a) ∧ invW (pwB a) = pwB (4 * a) ∧
    onW mir (pw a) = pw (4 * a) ∧ onW swp (pw a) = pwB (4 * a) ∧ onW swp (pwB a) = pw (4 * a) := by
  have h := below_iff.1 pw_run (a % 5) (Nat.mod_lt _ (by decide))
  simp only [Bool.and_eq_true, beq_iff_eq, pw_mod, pwB_mod] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have q : pw (4 * (a % 5)) = pw (4 * a) := pw_congr (by omega)
  have q' : pwB (4 * (a % 5)) = pwB (4 * a) := pwB_congr (by omega)
  rw [q] at h2 h4 h6; rw [q'] at h3 h5
  refine ⟨fun b => ?_, h2, h3, h4, h5, h6⟩
  have := below_iff.1 h1 (b % 5) (Nat.mod_lt _ (by decide))
  rw [Bool.and_eq_true, pw_mod, pwB_mod] at this
  have r : pw (a % 5 + b % 5) = pw (a + b) := pw_congr (by omega)
  have r' : pwB (a % 5 + b % 5) = pwB (a + b) := pwB_congr (by omega)
  rw [r, r'] at this
  exact ⟨same_of_check this.1, same_of_check this.2⟩
theorem pw_below (a) : Below 2 (pw a) := fun m hm => by
  unfold pw at hm; split at hm
  · exact absurd hm (List.not_mem_nil _)
  · rw [List.mem_singleton.1 hm]; omega
theorem pwB_below (a) : Below 2 (pwB a) := fun m hm => by
  unfold pwB at hm; split at hm
  · exact absurd hm (List.not_mem_nil _)
  · rw [List.mem_singleton.1 hm]; omega
theorem pw_length (a) : (pw a).length ≤ 1 := by unfold pw; split <;> simp
theorem pwB_length (a) : (pwB a).length ≤ 1 := by unfold pwB; split <;> simp
theorem two12 {w} (h : Below 2 w) : Below 12 w := h.mono (by decide)
theorem pw_zero {a} (h : a % 5 = 0) : pw a = [] := by unfold pw; rw [if_pos h]
theorem pwB_zero {a} (h : a % 5 = 0) : pwB a = [] := by unfold pwB; rw [if_pos h]
theorem pw_cancel (a) : Same (pw (4 * a) ++ pw a) [] := by have := ((pw_facts (4 * a)).1 a).1; rwa [pw_zero (a := 4 * a + a) (by omega)] at this
theorem pw_cancel' (a) : Same (pw a ++ pw (4 * a)) [] := by have := ((pw_facts a).1 (4 * a)).1; rwa [pw_zero (a := a + 4 * a) (by omega)] at this
theorem pwB_cancel' (a) : Same (pwB a ++ pwB (4 * a)) [] := by have := ((pw_facts a).1 (4 * a)).2; rwa [pwB_zero (a := a + 4 * a) (by omega)] at this

theorem invW_append (a b) : invW (a ++ b) = invW b ++ invW a := by unfold invW; rw [List.map_append, List.reverse_append]
theorem Same.inv {g h} (hg : Below 12 g) (hh : Below 12 h) (s : Same g h) : Same (invW g) (invW h) := by
  apply Same.cancel hg
  refine (same_inv hg).trans (Same.trans (same_inv hh).symm ?_)
  exact Same.app hh s.symm (Same.refl _)
theorem Same.left {g h k} (hk : Below 12 k) (s : Same g h) : Same (k ++ g) (k ++ h) := Same.app hk (Same.refl k) s
theorem Same.right {g h} (k) (hg : Below 12 g) (s : Same g h) : Same (g ++ k) (h ++ k) := Same.app hg s (Same.refl k)
theorem same_inv_inv {g} (h : Below 12 g) : Same (invW (invW g)) g := (same_invW (invW_below h) (same_inv' h)).symm

/-! ## Words between two turns of face 0 -/
/-- `g` is a word with at most `n` turns between two turns of face 0. -/
def S (n : Nat) (g : List Nat) : Prop := ∃ a b u, Below 2 u ∧ u.length ≤ n ∧ Same g (pw a ++ u ++ pw b)
theorem S.mono {n m g} (h : S n g) (l : n ≤ m) : S m g := let ⟨a, b, u, h1, h2, h3⟩ := h; ⟨a, b, u, h1, Nat.le_trans h2 l, h3⟩
theorem S.congr {n g h} (a : S n g) (s : Same h g) : S n h := let ⟨x, y, u, h1, h2, h3⟩ := a; ⟨x, y, u, h1, h2, s.trans h3⟩
theorem S.left {n g} (h : S n g) (x) : S n (pw x ++ g) := by
  obtain ⟨a, b, u, h1, h2, h3⟩ := h
  refine ⟨x + a, b, u, h1, h2, (h3.left (two12 (pw_below x))).trans ?_⟩
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc (pw x ++ pw a), List.append_assoc (pw (x + a))]
  exact ((pw_facts x).1 a).1.right _ (two12 ((pw_below x).append (pw_below a)))
theorem S.right {n g} (hg : Below 12 g) (h : S n g) (x) : S n (g ++ pw x) := by
  obtain ⟨a, b, u, h1, h2, h3⟩ := h
  refine ⟨a, b + x, u, h1, h2, (h3.right _ hg).trans ?_⟩
  rw [List.append_assoc]
  exact ((pw_facts b).1 x).1.left (two12 ((pw_below a).append h1))
theorem S.ends {n g a b} (hg : Below 12 g) (h : S n (pw a ++ g ++ pw b)) : S n g := by
  have A := two12 (pw_below a); have B := two12 (pw_below b); have A' := two12 (pw_below (4 * a))
  refine ((h.left (4 * a)).right (A'.append ((A.append hg).append B)) (4 * b)).congr (Same.symm ?_)
  rw [← List.append_assoc, ← List.append_assoc, List.append_assoc _ (pw b)]
  refine (Same.app ((A'.append A).append hg) ((pw_cancel a).right g (A'.append A)) (pw_cancel' b)).trans ?_
  rw [List.nil_append, List.append_nil]; exact Same.refl g
theorem S.inv {n g} (hg : Below 12 g) (h : S n g) : S n (invW g) := by
  obtain ⟨a, b, u, h1, h2, h3⟩ := h
  have := h3.inv hg (two12 (((pw_below a).append h1).append (pw_below b)))
  rw [invW_append, invW_append, (pw_facts a).2.1, (pw_facts b).2.1, ← List.append_assoc] at this
  exact ⟨_, _, invW u, invW_below h1, by rw [invW_length]; exact h2, this⟩
theorem onW_length (Y w) : (onW Y w).length = w.length := List.length_map _ _
theorem S.mir {n g} (hg : Below 12 g) (h : S n g) : S n (onW mir g) := by
  obtain ⟨a, b, u, h1, h2, h3⟩ := h
  have H := isSym mir_ok
  have := H.same hg (two12 (((pw_below a).append h1).append (pw_below b))) h3
  rw [onW_append, onW_append, (pw_facts a).2.2.2.1, (pw_facts b).2.2.2.1] at this
  exact ⟨_, _, onW Two.mir u, H.below2 h1, by rw [onW_length]; exact h2, this⟩

/-! ## Changes that keep the kind of a position -/
def chX (X : Nat) (g : List Nat) : List Nat := if X = 0 then g else if X = 1 then invW g else if X = 2 then onW mir g else onW mir (invW g)
def ch (t : Nat) (g : List Nat) : List Nat := pw (t % 5) ++ chX (t / 25) g ++ pw (t / 5)
theorem chX_below {X g} (h : Below 12 g) : Below 12 (chX X g) := by
  have H := isSym mir_ok
  unfold chX; split; exact h; split; exact invW_below h; split; exact H.below h; exact H.below (invW_below h)
theorem S.of_chX {n X g} (hg : Below 12 g) (h : S n (chX X g)) : S n g := by
  have H := isSym mir_ok
  have hi := invW_below hg
  unfold chX at h
  split at h; exact h
  split at h; exact (h.inv hi).congr (same_inv_inv hg).symm
  split at h; exact (h.mir (H.below hg)).congr (H.twice hg).symm
  exact (((h.mir (H.below hi)).congr (H.twice hi).symm).inv hi).congr (same_inv_inv hg).symm
theorem S.of_ch {n t g} (hg : Below 12 g) (h : S n (ch t g)) : S n g := (h.ends (chX_below hg)).of_chX hg

theorem mir_keep : ((below 18 fun l => decide (rd mir.e l < 18) && decide (rd swp.e l < 18)) && below 24 fun l => decide (rd mir.c l < 24) && decide (rd swp.c l < 24)) = true := by native_decide
theorem At.mir {g c e} (h : At g c e) : At (onW mir g) (cSym mir c) (eSym mir e) := by
  have k := mir_keep; simp only [Bool.and_eq_true, below_iff, decide_eq_true_eq] at k
  exact h.sym (isSym mir_ok) (fun l hl => (k.1 l hl).1) (fun l hl => (k.2 l hl).1)
theorem At.swp {g c e} (h : At g c e) : At (onW swp g) (cSym swp c) (eSym swp e) := by
  have k := mir_keep; simp only [Bool.and_eq_true, below_iff, decide_eq_true_eq] at k
  exact h.sym (isSym swp_ok) (fun l hl => (k.1 l hl).2) (fun l hl => (k.2 l hl).2)
theorem At.chX {g c e} (h : At g c e) (X) : At (chX X g) (cX X c) (eX X e) := by
  unfold Two.chX cX eX
  by_cases x0 : X = 0
  · rw [if_pos x0, if_pos x0, if_pos x0]; exact h
  rw [if_neg x0, if_neg x0, if_neg x0]
  by_cases x1 : X = 1
  · rw [if_pos x1, if_pos x1, if_pos x1]; exact h.inv
  rw [if_neg x1, if_neg x1, if_neg x1]
  by_cases x2 : X = 2
  · rw [if_pos x2, if_pos x2, if_pos x2]; exact h.mir
  rw [if_neg x2, if_neg x2, if_neg x2]
  exact h.inv.mir
theorem At.pre_pw {g c e} (h : At g c e) (a) : At (pw a ++ g) (cPw a c) (ePw a e) := by
  unfold cPw ePw
  by_cases n : a % 5 = 0
  · rw [pw_zero n, List.nil_append, List.foldr_nil, List.foldr_nil]; exact h
  · have p : pw a = [a % 5 - 1] := by unfold pw; rw [if_neg n]
    rw [p, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_nil]
    exact h.pre (by omega)
theorem At.ch {g c e} (h : At g c e) (t) : At (ch t g) (cCh t c) (eWord (ePw (t % 5) (eX (t / 25) e)) (pw (t / 5))) :=
  ((h.chX _).pre_pw _).word (pw_below _)

/-! ## Bits -/
theorem byte_run : (below 256 fun a => below 8 fun i => (UInt8.ofNat a &&& (1 <<< UInt8.ofNat i) != 0) == (UInt8.ofNat a &&& (1 <<< UInt8.ofNat i) != 0) &&
    below 8 fun j => !((UInt8.ofNat a ||| (1 <<< UInt8.ofNat i)) &&& (1 <<< UInt8.ofNat j) != 0) || i == j || (UInt8.ofNat a &&& (1 <<< UInt8.ofNat j) != 0)) = true := by native_decide
theorem byte_or {a : UInt8} {i j : Nat} (hi : i < 8) (hj : j < 8) (h : ((a ||| (1 <<< UInt8.ofNat i)) &&& (1 <<< UInt8.ofNat j) != 0) = true) :
    i = j ∨ (a &&& (1 <<< UInt8.ofNat j) != 0) = true := by
  have e : UInt8.ofNat a.toNat = a := by
    show (⟨Fin.ofNat a.val.val⟩ : UInt8) = a
    have : Fin.ofNat a.val.val = a.val := Fin.ext (Nat.mod_eq_of_lt a.val.isLt)
    rw [this]
  have := below_iff.1 byte_run a.toNat a.val.isLt
  have := below_iff.1 this i hi
  rw [Bool.and_eq_true] at this
  have := below_iff.1 this.2 j hj
  rw [e, h] at this
  simpa using this
theorem byte_zero : (below 8 fun j => !((0 : UInt8) &&& (1 <<< UInt8.ofNat j) != 0)) = true := by native_decide

theorem bit_setBit {B x y} (h : bit (setBit B x) y = true) : y = x ∨ bit B y = true := by
  unfold setBit at h
  split at h
  · next c =>
    unfold bit at h ⊢
    have sz : (B.set ⟨x / 8, c⟩ (B.get ⟨x / 8, c⟩ ||| (1 <<< UInt8.ofNat (x % 8)))).size = B.size := Array.size_set _ _ _
    split at h
    · next d =>
      rw [sz] at d
      rw [dif_pos d]
      have g : (B.set ⟨x / 8, c⟩ (B.get ⟨x / 8, c⟩ ||| (1 <<< UInt8.ofNat (x % 8)))).get ⟨y / 8, by rw [sz]; exact d⟩ =
          if x / 8 = y / 8 then B.get ⟨x / 8, c⟩ ||| (1 <<< UInt8.ofNat (x % 8)) else B.get ⟨y / 8, d⟩ := Array.get_set B.data ⟨x / 8, c⟩ (y / 8) d _
      rw [g] at h
      split at h
      · next e =>
        rcases byte_or (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h with a | a
        · left; omega
        · right
          have : (⟨x / 8, c⟩ : Fin B.size) = ⟨y / 8, d⟩ := Fin.ext e
          rwa [this] at a
      · exact Or.inr h
    · exact absurd h (by decide)
  · exact Or.inr h
theorem get_zero {n i : Nat} (h : i < (mkArray n (0 : UInt8)).size) : (mkArray n (0 : UInt8))[i] = 0 := by
  have a : (mkArray n (0 : UInt8))[i] = (List.replicate n (0 : UInt8)).get ⟨i, h⟩ := rfl
  rw [a]
  exact List.eq_of_mem_replicate (List.get_mem _ _ _)
theorem bit_zero {n y} : bit ⟨mkArray n 0⟩ y = false := by
  unfold bit
  split
  · next h =>
    have e : (⟨mkArray n 0⟩ : ByteArray).get ⟨y / 8, h⟩ = 0 := get_zero (n := n) h
    rw [e]
    have := below_iff.1 byte_zero (y % 8) (Nat.mod_lt _ (by decide))
    rwa [Bool.not_eq_true'] at this
  · rfl
end Megaminx.Two
