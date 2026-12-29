import Megaminx.Marks
import Megaminx.Bound
/-! # Two faces: from the finished search to 24 turns -/
namespace Megaminx.Two

theorem tabs_ok : TabsOK (mkTabs ()) := by
  refine ⟨fun h hh t ht => ?_, fun h hh t ht => ?_, fun h hh t ht => ?_⟩
  · unfold mkTabs; dsimp only
    rw [rd_buildA (by omega), show (h * 738 + t) / 738 = h by omega, show (h * 738 + t) % 738 = t by omega]
  · unfold mkTabs; dsimp only
    rw [rd_buildA (by omega), show (h * 738 + t) / 738 = h by omega, show (h * 738 + t) % 738 = t by omega]
  · unfold mkTabs; dsimp only
    rw [rd_buildA (by omega), show (h * 738 + t) / 738 = h by omega, show (h * 738 + t) % 738 = t by omega]
theorem tab_x {X e} (hX : X < 4) (he : e < 181440) : rd (mkTabs ()).x (X * 181440 + e) = eX X e := by
  unfold mkTabs
  rw [rd_buildA (by omega), show (X * 181440 + e) / 181440 = X by omega, show (X * 181440 + e) % 181440 = e by omega]
theorem tab_lr {a e} (ha : a < 25) (he : e < 181440) : rd (mkTabs ()).lr (a * 181440 + e) = eWord (ePw (a % 5) e) (pw (a / 5)) := by
  unfold mkTabs; dsimp only
  rw [rd_buildA (by omega)]
  rw [show (a * 181440 + e) / 181440 = a by omega, show (a * 181440 + e) % 181440 = e by omega]
theorem tab_rm {i e} (hi : i < 21) (he : e < 181440) : rd (mkTabs ()).rm (i * 181440 + e) = eWord e (then2 i) := by
  unfold mkTabs; dsimp only
  rw [rd_buildA (by omega), show (i * 181440 + e) / 181440 = i by omega, show (i * 181440 + e) % 181440 = e by omega]
theorem tab_se {e} (he : e < 181440) : rd (mkTabs ()).se e = eSym swp e := by
  unfold mkTabs; exact rd_buildA he

structure DataOK (D : Data) : Prop where
  T : D.T = mkTabs ()
  nf : ∀ c, c < 44089920 → 100 ≤ rd D.nf c ∧ rd D.nf c / 100 ≤ nReps ∧ cCh (rd D.nf c % 100) c = rd D.rs (rd D.nf c / 100 - 1)
  R : ∀ z, z < nReps → rd D.rs z < 44089920 → RowOK (rd D.rs z) (getR D.R z)

theorem right_inv {g v w} (hg : Below 12 g) (hv : Below 12 v) (s : Same (g ++ v) w) : Same g (w ++ invW v) := by
  refine Same.trans ?_ (s.right (invW v) (hg.append hv))
  rw [List.append_assoc]
  have := (same_inv hv).left hg
  rw [List.append_nil] at this
  exact this.symm
theorem one_pw (y : Nat) (h : y < 4) : [y] = pw (y + 1) := by unfold pw; rw [if_neg (by omega), show (y + 1) % 5 - 1 = y by omega]
theorem one_pwB (y : Nat) (h : y < 4) : [4 + y] = pwB (y + 1) := by unfold pwB; rw [if_neg (by omega), show (y + 1) % 5 + 3 = 4 + y by omega]
theorem then2_eq {i} (h : i < 20) : then2 i = pw (i / 4) ++ pwB (i % 4 + 1) := by unfold then2; rw [if_pos h, one_pwB _ (Nat.mod_lt _ (by decide))]
theorem then2_below (i) : Below 2 (then2 i) := by
  by_cases h : i < 20
  · rw [then2_eq h]; exact (pw_below _).append (pwB_below _)
  · unfold then2; rw [if_neg h]; exact Below.nil
theorem then2_S {g i} (hg : Below 12 g) (h : S 19 (g ++ then2 i)) : S 21 g := by
  by_cases c : i < 20
  · obtain ⟨a, b, u, u1, u2, u3⟩ := h
    have := right_inv hg (two12 (then2_below i)) u3
    rw [then2_eq c, invW_append, (pw_facts _).2.1, (pw_facts _).2.2.1] at this
    refine ⟨a, 4 * (i / 4), u ++ pw b ++ pwB (4 * (i % 4 + 1)), (u1.append (pw_below b)).append (pwB_below _), ?_, this.trans ?_⟩
    · have := pw_length b; have := pwB_length (4 * (i % 4 + 1))
      simp only [List.length_append]; omega
    · simp only [List.append_assoc]; exact Same.refl _
  · unfold then2 at h; rw [if_neg c, List.append_nil] at h; exact h.mono (by decide)

section
variable {D : Data} (O : DataOK D)
/-- The representative of the kind of `g`. -/
theorem DataOK.rep {g c e} (h : At g c e) : ∃ t z x, rd D.nf c = 100 * (z + 1) + t ∧ t < 100 ∧ z < nReps ∧ At (ch t g) (rd D.rs z) x ∧
    x = eWord (ePw (t % 5) (eX (t / 25) e)) (pw (t / 5)) := by
  obtain ⟨a, b, d⟩ := O.nf c h.c.1
  refine ⟨rd D.nf c % 100, rd D.nf c / 100 - 1, _, by omega, Nat.mod_lt _ (by decide), by omega, ?_, rfl⟩
  have := h.ch (rd D.nf c % 100)
  rwa [d] at this
theorem DataOK.look {g c e i} (h : At g c e) (hi : i < 21) (b : Look.has D.T (look D (cWord c (then2 i)) i) e = true) : S 19 (g ++ then2 i) := by
  have a := h.word (then2_below i)
  obtain ⟨t, z, x, v, t1, z1, r, xe⟩ := O.rep a
  unfold Look.has Two.look at b
  dsimp only at b
  rw [v, show (100 * (z + 1) + t) % 100 = t by omega, show (100 * (z + 1) + t) / 100 - 1 = z by omega, O.T, tab_rm hi h.e.1,
    tab_x (by omega) a.e.1, tab_lr (Nat.mod_lt _ (by decide)) (a.chX (t / 25)).e.1, show t % 25 % 5 = t % 5 by omega,
    pw_congr (a := t % 25 / 5) (b := t / 5) (by omega), ← xe] at b
  obtain ⟨g', g1, g2⟩ := O.R z z1 r.c.1 x b
  exact (g2.congr (r.same g1)).of_ch a.i.st.legal
theorem DataOK.has21 {g c e} (h : At g c e) (b : has21 D.T (looks D c) e = true) : S 21 g := by
  unfold Two.has21 at b
  have : ∃ i, i < 21 ∧ Look.has D.T ((looks D c).getD i ⟨⟨#[]⟩, 0, 0, 0⟩) e = true := by
    apply Classical.byContradiction; intro n
    have : (below 21 fun i => !Look.has D.T ((looks D c).getD i ⟨⟨#[]⟩, 0, 0, 0⟩) e) = true := below_iff.2 fun i hi => by
      cases q : Look.has D.T ((looks D c).getD i ⟨⟨#[]⟩, 0, 0, 0⟩) e
      · rfl
      · exact absurd ⟨i, hi, q⟩ n
    rw [this] at b; exact absurd b (by decide)
  obtain ⟨i, i1, i2⟩ := this
  unfold looks at i2
  rw [getD_ofFn i1] at i2
  exact then2_S h.i.st.legal (O.look h i1 i2)

/-- `g` is a word with at most `n` turns of any faces. -/
def Sol (n : Nat) (g : List Nat) : Prop := ∃ v, Below 12 v ∧ v.length ≤ n ∧ Same g v
theorem S.sol {n g} (h : S n g) : Sol (n + 2) g := by
  obtain ⟨a, b, u, u1, u2, u3⟩ := h
  refine ⟨_, two12 (((pw_below a).append u1).append (pw_below b)), ?_, u3⟩
  have := pw_length a; have := pw_length b
  simp only [List.length_append]; omega
theorem Sol.mono {n m g} (h : Sol n g) (l : n ≤ m) : Sol m g := let ⟨v, a, b, c⟩ := h; ⟨v, a, Nat.le_trans b l, c⟩
theorem S.swapped {n g} (hg : Below 12 g) (h : S n (onW swp g)) : ∃ a b u, Below 2 u ∧ u.length ≤ n ∧ Same g (pwB a ++ u ++ pwB b) := by
  obtain ⟨a, b, u, u1, u2, u3⟩ := h
  have H := isSym swp_ok
  have := H.same (H.below hg) (two12 (((pw_below a).append u1).append (pw_below b))) u3
  rw [onW_append, onW_append, (pw_facts a).2.2.2.2.1, (pw_facts b).2.2.2.2.1] at this
  exact ⟨_, _, _, H.below2 u1, by rw [onW_length]; exact u2, (H.twice hg).symm.trans this⟩
theorem DataOK.swap21 {g c e} (h : At g c e) (b : swap21 D c e = true) : S 21 (onW swp g) := by
  unfold Two.swap21 at b
  rw [O.T, tab_se h.e.1, ← O.T] at b
  exact O.has21 h.swp b

theorem hard_ok {H g c e} (h : At g c e) (b : hard H c e = true) : Sol 24 g := by
  unfold hard at b
  dsimp only at b
  generalize H.w.getD (findK H.k (181440 * c + e) 20 0 H.k.size) (List.replicate 25 0) = w at b
  unfold inOK at b
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, below_iff, Bool.or_eq_true, beq_iff_eq] at b
  obtain ⟨⟨⟨b1, ⟨b2, b3⟩, b4⟩, b5⟩, b6⟩ := b
  have k := small_counts
  have i : In w := ⟨⟨b2, fun l hl q => (b3 l hl).1.resolve_left (by omega), fun l hl q => (b3 l hl).2.resolve_left (by omega)⟩, fun x hx => b4 x hx⟩
  have a : At w c e := ⟨i, b5 ▸ corner_rank i fun _ _ => rfl, b6 ▸ edge_rank i fun _ _ => rfl⟩
  exact ⟨w, b2, b1, h.same a⟩

theorem after_lo {i} (h : i < 20) : after i = pw (i / 4) ++ pwB (i % 4 + 1) := by unfold after; rw [if_pos h, one_pwB _ (Nat.mod_lt _ (by decide))]
theorem after_hi {i} (h : ¬ i < 20) : after i = pwB (i / 4) ++ pw (i % 4 + 1) := by unfold after; rw [if_neg h, one_pw _ (Nat.mod_lt _ (by decide))]
theorem DataOK.solv {H g c e} (h : At g c e) (b : solv D H c e = true) : Sol 24 g := by
  unfold Two.solv at b
  rw [Bool.or_eq_true] at b
  rcases b with b | b
  · have : ∃ i, i < 40 ∧ (if i < 20 then Two.swap21 D (cWord c (after i)) (eWord e (after i)) else Two.has21 D.T (looks D (cWord c (after i))) (eWord e (after i))) = true := by
      apply Classical.byContradiction; intro n
      have : (below 40 fun i =>
          let c' := cWord c (after i); let e' := eWord e (after i)
          !(if i < 20 then Two.swap21 D c' e' else Two.has21 D.T (looks D c') e')) = true := below_iff.2 fun i hi => by
        dsimp only
        cases q : (if i < 20 then Two.swap21 D (cWord c (after i)) (eWord e (after i)) else Two.has21 D.T (looks D (cWord c (after i))) (eWord e (after i)))
        · rfl
        · exact absurd ⟨i, hi, q⟩ n
      rw [this] at b; exact absurd b (by decide)
    obtain ⟨i, _, i2⟩ := this
    have hg := h.i.st.legal
    split at i2
    · next l =>
      have B : Below 2 (after i) := by rw [after_lo l]; exact (pw_below _).append (pwB_below _)
      have a := h.word B
      obtain ⟨x, y, u, u1, u2, u3⟩ := (O.swap21 a i2).swapped a.i.st.legal
      have := right_inv hg (two12 B) u3
      rw [after_lo l, invW_append, (pw_facts _).2.1, (pw_facts _).2.2.1] at this
      have X := pwB_below x; have Y := pwB_below y
      refine ⟨pwB x ++ u ++ (pwB (y + 4 * (i % 4 + 1)) ++ pw (4 * (i / 4))), two12 ((X.append u1).append ((pwB_below _).append (pw_below _))), ?_, this.trans ?_⟩
      · have := pwB_length x; have := pwB_length (y + 4 * (i % 4 + 1)); have := pw_length (4 * (i / 4))
        simp only [List.length_append]; omega
      · rw [List.append_assoc (pwB x ++ u), ← List.append_assoc (pwB y)]
        exact (((pw_facts y).1 _).2.right _ (two12 (Y.append (pwB_below _)))).left (two12 (X.append u1))
    · next l =>
      have B : Below 2 (after i) := by rw [after_hi l]; exact (pwB_below _).append (pw_below _)
      have a := h.word B
      obtain ⟨x, y, u, u1, u2, u3⟩ := O.has21 a i2
      have := right_inv hg (two12 B) u3
      rw [after_hi l, invW_append, (pw_facts _).2.1, (pw_facts _).2.2.1] at this
      have X := pw_below x; have Y := pw_below y
      refine ⟨pw x ++ u ++ (pw (y + 4 * (i % 4 + 1)) ++ pwB (4 * (i / 4))), two12 ((X.append u1).append ((pw_below _).append (pwB_below _))), ?_, this.trans ?_⟩
      · have := pw_length x; have := pw_length (y + 4 * (i % 4 + 1)); have := pwB_length (4 * (i / 4))
        simp only [List.length_append]; omega
      · rw [List.append_assoc (pw x ++ u), ← List.append_assoc (pw y)]
        exact (((pw_facts y).1 _).1.right _ (two12 (Y.append (pw_below _)))).left (two12 (X.append u1))
  · exact hard_ok h b

theorem Sol.of_chX {n X g} (hg : Below 12 g) (h : Sol n (chX X g)) : Sol n g := by
  have H := isSym mir_ok
  have hi := invW_below hg
  have I : ∀ {g}, Below 12 g → Sol n g → Sol n (invW g) := fun hg ⟨v, a, b, c⟩ => ⟨invW v, invW_below a, by rw [invW_length]; exact b, c.inv hg a⟩
  have M : ∀ {g}, Below 12 g → Sol n g → Sol n (onW mir g) := fun hg ⟨v, a, b, c⟩ => ⟨_, H.below a, by rw [onW_length]; exact b, H.same hg a c⟩
  have C : ∀ {g h}, Sol n g → Same h g → Sol n h := fun ⟨v, a, b, c⟩ s => ⟨v, a, b, s.trans c⟩
  unfold chX at h
  split at h; exact h
  split at h; exact C (I hi h) (same_inv_inv hg).symm
  split at h; exact C (M (H.below hg) h) (H.twice hg).symm
  exact C (I hi (C (M (H.below hi) h) (H.twice hi).symm)) (same_inv_inv hg).symm

theorem DataOK.cell {H z g x} (z1 : z < nReps) (h : At g (rd D.rs z) x) (b : cellOK D H z = true) :
    S 21 g ∨ ∀ ab, ab < 25 → Sol 24 (pw (ab % 5) ++ g ++ pw (ab / 5)) := by
  unfold cellOK at b
  dsimp only at b
  have b := below_iff.1 b x h.e.1
  rw [Bool.or_eq_true, below_iff] at b
  rcases b with b | b
  · exact Or.inl (O.has21 h b)
  · right
    intro ab hab
    have b := b ab hab
    rw [getD_ofFn hab] at b
    dsimp only at b
    rw [O.T, tab_lr hab h.e.1, ← O.T] at b
    have a := (h.pre_pw (ab % 5)).word (pw_below (ab / 5))
    rw [Bool.or_eq_true] at b
    rcases b with b | b
    · have b : Two.swap21 D _ _ = true := b
      obtain ⟨p, q, u, u1, u2, u3⟩ := (O.swap21 a b).swapped a.i.st.legal
      refine ⟨_, two12 (((pwB_below p).append u1).append (pwB_below q)), ?_, u3⟩
      have := pwB_length p; have := pwB_length q
      simp only [List.length_append]; omega
    · exact O.solv a b
theorem DataOK.all {H} (b : ∀ z, z < nReps → cellOK D H z = true) {g} (h : In g) : Sol 24 g := by
  obtain ⟨c, e, a⟩ := h.at
  obtain ⟨t, z, x, _, _, z1, r, _⟩ := O.rep a
  have hg := h.st.legal
  rcases O.cell z1 r (b z z1) with s | s
  · exact (s.of_ch hg).sol.mono (by decide)
  · have pq : ∀ p q : Nat, (p % 5 + 5 * (q % 5)) % 5 % 5 = p % 5 ∧ (p % 5 + 5 * (q % 5)) / 5 % 5 = q % 5 := fun p q => by omega
    have s := s (4 * (t % 5) % 5 + 5 * (4 * (t / 5) % 5)) (by omega)
    rw [pw_congr (a := (4 * (t % 5) % 5 + 5 * (4 * (t / 5) % 5)) % 5) (b := 4 * (t % 5)) (pq _ _).1,
      pw_congr (a := (4 * (t % 5) % 5 + 5 * (4 * (t / 5) % 5)) / 5) (b := 4 * (t / 5)) (pq _ _).2] at s
    obtain ⟨v, v1, v2, v3⟩ := s
    refine Sol.of_chX (X := t / 25) hg ⟨v, v1, v2, Same.trans (Same.symm ?_) v3⟩
    have G := chX_below (X := t / 25) hg
    have A := two12 (pw_below (4 * (t % 5))); have A' := two12 (pw_below (t % 5))
    unfold ch
    rw [← List.append_assoc, ← List.append_assoc, List.append_assoc _ (pw (t / 5))]
    refine (Same.app ((A.append A').append G) ((pw_cancel (t % 5)).right _ (A.append A')) (pw_cancel' (t / 5))).trans ?_
    rw [List.nil_append, List.append_nil]; exact Same.refl _
end

theorem rows_get {T B rs n z} (hz : z < n) : getR (rows T B rs n) z = row T B (rd rs z) := by
  have l : z / 64 < n / 64 + 1 := by omega
  unfold getR rows
  dsimp only
  rw [getD_ofFn l, getD_ofFn l]
  show (Array.ofFn (n := 64) fun i => if 64 * (z / 64) + i.val < n then row T B (rd rs (64 * (z / 64) + i.val)) else ⟨#[]⟩).getD (z % 64) ⟨#[]⟩ = _
  rw [getD_ofFn (Nat.mod_lt _ (by decide))]
  dsimp only
  rw [show 64 * (z / 64) + z % 64 = z by omega, if_pos hz]

theorem data_ok {P : Reps} {B : Back} (h1 : repsOK P = true) (h2 : BackOK B) : DataOK ⟨mkTabs (), P.nf, P.rs, rows (mkTabs ()) B P.rs nReps⟩ where
  T := rfl
  nf c hc := by
    unfold repsOK at h1
    have := checkAll_ok (by decide) h1 hc
    dsimp only at this ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  R z hz hc := by
    dsimp only at hc ⊢
    rw [rows_get hz]; exact row_ok tabs_ok h2 hc
theorem of_sol (h : ∀ g, In g → Sol 24 g) : TwoFaces 24 := fun g s u => by
  obtain ⟨v, v1, v2, v3⟩ := h g ⟨s, u⟩
  have q := (v3.right (invW v) s.legal).trans (same_inv v1)
  exact ⟨invW v, invW_below v1, by rw [invW_length]; exact v2, s.legal.append (invW_below v1), fun l hl _ => (q l hl).1, fun l hl _ => (q l hl).2⟩
/-- The last step with the tables as variables. -/
theorem of_cells {D : Data} {H : Hard} (O : DataOK D) (c : checkAll nReps 64 (cellOK D H) = true) : TwoFaces 24 := by
  have q : ∀ z, z < nReps → cellOK D H z = true := fun z hz => @checkAll_ok nReps 64 (cellOK D H) (by decide) c z hz
  exact of_sol fun g i => O.all q i
theorem of_pairs {H P B} (h : pairs (mkTabs ()) P B H = true) : TwoFaces 24 := by
  unfold pairs Runtime.markPersistent at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_cells (data_ok h.1.1 (back_ok h.1.2)) h.2
theorem persistent {α : Type} (a : α) : Runtime.markPersistent a = a := rfl
theorem twoFaces_eq (H) : twoFaces H = pairs (Runtime.markPersistent (mkTabs ())) (Runtime.markPersistent (mkReps ()))
    (Runtime.markPersistent (mkBack (Runtime.markPersistent (mkTabs ())).et)) (Runtime.markPersistent H) := by unfold twoFaces; exact rfl
/-- The finished search gives 24 turns for every position of two faces without flipped edges. -/
theorem two_faces {H} (h : twoFaces H = true) : TwoFaces 24 := by
  rw [twoFaces_eq, persistent, persistent, persistent, persistent] at h
  exact of_pairs (H := H) (P := mkReps ()) (B := mkBack (mkTabs ()).et) h
end Megaminx.Two
