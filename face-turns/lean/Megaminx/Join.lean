import Megaminx.Sound
/-! # Two stages searched together -/
namespace Megaminx

/-- Row of the pieces that the first stage has to solve. -/
def xE (S : Stage) (g : List Nat) : Nat := idx S.nE S.kE fun j => follow EM g (2 * (nEdge S.b + j))
def xC (S : Stage) (g : List Nat) : Nat := idx S.nC S.kC fun j => follow CM g (3 * (nCorner S.b + j))

/-- What we need about the first stage. -/
structure StageOK (S : Stage) : Prop where
  eq : S = mkStage S.a S.b
  a : S.a < 13
  ba : S.b ≤ S.a
  e : 1 ≤ nEdge S.b ∧ nEdge S.b ≤ nEdge S.a
  c : 1 ≤ nCorner S.b ∧ nCorner S.b ≤ nCorner S.a

section
variable {S : Stage} (H : StageOK S)
theorem StageOK.kE : S.kE = nEdge S.a - nEdge S.b := by rw [H.eq]; rfl
theorem StageOK.kC : S.kC = nCorner S.a - nCorner S.b := by rw [H.eq]; rfl
theorem StageOK.nE : S.nE = 2 * nEdge S.a := by rw [H.eq]; rfl
theorem StageOK.nC : S.nC = 3 * nCorner S.a := by rw [H.eq]; rfl
theorem StageOK.digitE {g} (h : State S.a g) : ∀ j, j < S.kE → follow EM g (2 * (nEdge S.b + j)) < S.nE := by
  intro j hj
  have := H.kE; have := H.e; have := goodE.le _ H.a
  rw [H.nE]; exact goodE.fixed_lt h.legal h.edge (by omega) (by omega)
theorem StageOK.digitC {g} (h : State S.a g) : ∀ j, j < S.kC → follow CM g (3 * (nCorner S.b + j)) < S.nC := by
  intro j hj
  have := H.kC; have := H.c; have := goodC.le _ H.a
  rw [H.nC]; exact goodC.fixed_lt h.legal h.corner (by omega) (by omega)

theorem StageOK.edge_home {g} (h' : State S.a g) (he : ∀ j, j < S.kE → follow EM g (2 * (nEdge S.b + j)) = 2 * (nEdge S.b + j)) : Fixed EM 2 nEdge S.b g := by
  have E := goodE.le _ H.a; have kE := H.kE; have e := H.e
  have two : ∀ {x}, nxt 2 (2 * x) = 2 * x + 1 := by intro x; unfold nxt; omega
  intro l hl k
  by_cases q : 2 * nEdge S.a ≤ l
  · exact h'.edge l hl q
  · have := he (l / 2 - nEdge S.b) (by omega)
    rw [show 2 * (nEdge S.b + (l / 2 - nEdge S.b)) = 2 * (l / 2) by omega] at this
    by_cases o : l = 2 * (l / 2)
    · rw [o]; exact this
    · have p := goodE.follow_nxt h'.legal (l := 2 * (l / 2)) (by omega)
      rw [this, two] at p
      rw [show l = 2 * (l / 2) + 1 by omega]; exact p
theorem StageOK.corner_home {g} (h' : State S.a g) (hc : ∀ j, j < S.kC → follow CM g (3 * (nCorner S.b + j)) = 3 * (nCorner S.b + j)) : Fixed CM 3 nCorner S.b g := by
  have C := goodC.le _ H.a; have kC := H.kC; have c := H.c
  have thr : ∀ {x}, nxt 3 (3 * x) = 3 * x + 1 := by intro x; unfold nxt; omega
  have thr' : ∀ {x}, nxt 3 (3 * x + 1) = 3 * x + 2 := by intro x; unfold nxt; omega
  intro l hl k
  by_cases q : 3 * nCorner S.a ≤ l
  · exact h'.corner l hl q
  · have := hc (l / 3 - nCorner S.b) (by omega)
    rw [show 3 * (nCorner S.b + (l / 3 - nCorner S.b)) = 3 * (l / 3) by omega] at this
    have p := goodC.follow_nxt h'.legal (l := 3 * (l / 3)) (by omega)
    rw [this, thr] at p
    have p' := goodC.follow_nxt h'.legal (l := 3 * (l / 3) + 1) (by omega)
    rw [p, thr'] at p'
    have : l = 3 * (l / 3) ∨ l = 3 * (l / 3) + 1 ∨ l = 3 * (l / 3) + 2 := by omega
    rcases this with o | o | o
    · rw [o]; exact this
    · rw [o]; exact p
    · rw [o]; exact p'
theorem StageOK.edge_of_home {g} (h' : State S.a g) (he : xE S g = homeDigits 2 S.nE S.kE (S.nE / 2 - 1)) : Fixed EM 2 nEdge S.b g := by
  have E := goodE.le _ H.a; have kE := H.kE; have e := H.e; have nE := H.nE
  apply H.edge_home h'
  intro j hj
  unfold xE at he
  rw [home_idx _ _ (by omega)] at he
  have := idx_inj (H.digitE h') (fun j hj => by omega) he j hj
  rw [this]; omega
theorem StageOK.corner_of_home {g} (h' : State S.a g) (hc : xC S g = homeDigits 3 S.nC S.kC (S.nC / 3 - 1)) : Fixed CM 3 nCorner S.b g := by
  have C := goodC.le _ H.a; have kC := H.kC; have c := H.c; have nC := H.nC
  apply H.corner_home h'
  intro j hj
  unfold xC at hc
  rw [home_idx _ _ (by omega)] at hc
  have := idx_inj (H.digitC h') (fun j hj => by omega) hc j hj
  rw [this]; omega

theorem StageOK.solves {g w} (h : State S.a g) (hs : solves S w (xE S g) (xC S g) = true) : Below S.a w ∧ State S.b (g ++ w) := by
  unfold Megaminx.solves at hs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  obtain ⟨⟨hw, he⟩, hc⟩ := hs
  have h' := h.append H.a hw
  have E : xE S (g ++ w) = moveE (follow EM w) S.nE S.kE (xE S g) := by
    unfold xE; rw [moveE_idx (H.digitE h)]; exact idx_congr fun j _ => follow_append _ _ _ _
  have C : xC S (g ++ w) = moveE (follow CM w) S.nC S.kC (xC S g) := by
    unfold xC; rw [moveE_idx (H.digitC h)]; exact idx_congr fun j _ => follow_append _ _ _ _
  exact ⟨hw, h'.legal, H.edge_of_home h' (E.trans he), H.corner_of_home h' (C.trans hc)⟩

/-! ## The joined search -/
variable {X : Ctx} {st : List Nat → Nat} (M : Model X.P st) (hb : X.P.a = S.b)

/-- Some word of at most `T` turns takes `g` to the target. -/
def Done (X : Ctx) (st : List Nat → Nat) (a : Nat) (g : List Nat) : Prop := ∃ v, Below a v ∧ v.length ≤ X.T ∧ State X.P.a (g ++ v) ∧ Home X.P st (g ++ v)
def Keep (X : Ctx) (st : List Nat → Nat) (a : Nat) (g w0 : List Nat) (R : Open) : Prop := R.OK ∧ (InS X.P st R (g ++ w0) ∨ Done X st a g)

theorem StageOK.finish {g w t} (hg : State S.a g) (hw : Below S.a w) (hs : State X.P.a (g ++ w)) (L : Level X.P st (X.T - t) (X.L.getD (X.T - t) #[]))
    (l1 : w.length ≤ t) (l2 : t ≤ X.T) (hb : X.P.a = S.b) (h : Has X.P st (X.L.getD (X.T - t) #[]) (g ++ w)) : Done X st S.a g := by
  obtain ⟨u, a1, a2, a3⟩ := L _ hs h
  refine ⟨w ++ u, hw.append (a1.mono (by rw [hb]; exact H.ba)), by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [← List.append_assoc]; exact hs.append (by rw [hb]; exact Nat.lt_of_le_of_lt H.ba H.a) a1
  · rw [← List.append_assoc]; exact a3

theorem _root_.Megaminx.fw_eq {M} : ∀ {p l}, fw M p l = follow M p.reverse l
  | [], _ => rfl
  | m :: p, l => by rw [List.reverse_cons, follow_append, ← fw_eq]; rfl
theorem leaf_keep {g w0 path len R} (L : ∀ t, Level X.P st (X.T - t) (X.L.getD (X.T - t) #[])) (hg : State S.a g) (hw0 : Below S.a w0)
    (h0 : State X.P.a (g ++ w0)) (K : Keep X st S.a g w0 R) :
    Keep X st S.a g w0 (leaf X (invMap EM w0) (invMap CM w0) S (xE S g) (xC S g) path len R) := by
  unfold leaf
  dsimp only
  simp only [fw_eq]
  split
  · exact K
  split
  · exact K
  · next c =>
    rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨c1, c2, c3⟩ := c
    generalize path.reverse = w at *
    obtain ⟨hw, hs⟩ := H.solves hg c1
    rw [← hb] at hs
    have h12 : Below 12 w0 := hw0.mono (by have := H.a; omega)
    have fe : ∀ l, l < 60 → follow EM w (rd (invMap EM w0) (follow EM (g ++ w0) l)) = follow EM (g ++ w) l := fun l hl => by
      rw [follow_append, invMap_spec goodE h12 (goodE.follow_lt hg.legal hl), follow_append]
    have fc : ∀ l, l < 60 → follow CM w (rd (invMap CM w0) (follow CM (g ++ w0) l)) = follow CM (g ++ w) l := fun l hl => by
      rw [follow_append, invMap_spec goodC h12 (goodC.follow_lt hg.legal hl), follow_append]
    have row := M.row (fun l => follow EM w (rd (invMap EM w0) l)) (g ++ w0) (g ++ w) h0 hs fe
    have c60 := M.c60; have t2 := M.two
    have fc0 : follow CM w (rd (invMap CM w0) (k0 X.P.a (g ++ w0))) = k0 X.P.a (g ++ w) := by
      unfold k0; exact fc _ (show 3 * nCorner X.P.a - 3 < 60 by omega)
    have fc1 : (if X.P.two then follow CM w (rd (invMap CM w0) (k1 X.P (g ++ w0))) else 0) = k1 X.P (g ++ w) := by
      unfold k1
      split
      · exact fc (3 * nCorner X.P.a - 6) (by omega)
      · rfl
    have fin := H.finish hg hw hs (L len) c2 c3 hb
    split
    · -- long list
      have k := keepBig_ok X.P (X.L.getD (X.T - len) #[]) (X.P.prep fun l => follow EM w (rd (invMap EM w0) l))
        (Array.ofFn (n := X.P.nC) fun l => follow CM w (rd (invMap CM w0) l.val)) X.P.nC R.ix R.w R.ix.size 0 0 _ ⟨#[], #[]⟩ rfl empty_ok
      refine ⟨k.1, ?_⟩
      rcases K.2 with ⟨j, j1, j2, j3⟩ | d
      · rcases k.2.2 j (Nat.zero_le _) (by omega) _ j3 with r | r
        · left; rw [j2] at r; exact r
        · right; apply fin
          rw [j2, M.cell_div h0, M.cell_mod h0, M.act _ _ (M.lt _ h0), row, rd_ofFn (M.k0_lt h0)] at r
          have e : (if X.P.two then rd (Array.ofFn (n := X.P.nC) fun l => follow CM w (rd (invMap CM w0) l.val)) (k1 X.P (g ++ w0)) else 0) = k1 X.P (g ++ w) := by
            rw [← fc1]
            split
            · next t => rw [rd_ofFn (by have := M.k1_lt h0; rwa [M.n1, if_pos t] at this)]
            · rfl
          rw [e] at r
          unfold Has cell; rw [← fc0]; exact r
      · exact Or.inr d
    · have k := keepSmall_ok X.P (X.L.getD (X.T - len) #[]) (fun l => follow EM w (rd (invMap EM w0) l))
        (fun l => follow CM w (rd (invMap CM w0) l)) R.ix R.w R.ix.size 0 ⟨#[], #[]⟩ empty_ok
      refine ⟨k.1, ?_⟩
      rcases K.2 with ⟨j, j1, j2, j3⟩ | d
      · rcases k.2.2 j (Nat.zero_le _) (by omega) _ j3 with r | r
        · left; rw [j2] at r; exact r
        · right; apply fin
          rw [j2, M.cell_div h0, M.cell_mod h0, row, fc1] at r
          unfold Has cell; rw [← fc0]; exact r
      · exact Or.inr d

/-- Whatever the word finder does, it only changes the list through `leaf`. -/
theorem dfs_keep {Q : Open → Prop} {G ie ic e0 c0 len} (hl : ∀ path R, Q R → Q (leaf X ie ic S e0 c0 path len R)) :
    ∀ n last path e c R, Q R → Q (dfs X G ie ic S e0 c0 len n last path e c R)
  | 0, _, path, _, _, R, h => by unfold dfs; exact hl path R h
  | n + 1, last, path, e, c, R, h => by
    unfold dfs
    dsimp only
    split
    · exact h
    have key : ∀ r ms R, Q R → Q (dfs.go X G ie ic S e0 c0 len n path e c r ms R) := by
      intro r
      induction r with
      | zero => intro _ _ h; unfold dfs.go; exact h
      | succ r ih =>
        intro ms R h
        unfold dfs.go
        split
        · exact h
        · split
          · exact h
          · apply ih
            split
            · exact dfs_keep hl _ _ _ _ _ _ h
            · exact h
    exact key _ _ _ h

theorem lengths_keep {Q : Open → Prop} {G ie ic e0 c0} (hl : ∀ len path R, Q R → Q (leaf X ie ic S e0 c0 path len R)) :
    ∀ r len R, Q R → Q (lengths X G ie ic S e0 c0 r len R)
  | 0, _, _, h => by unfold lengths; exact h
  | r + 1, len, R, h => by
    unfold lengths
    split
    · exact h
    · exact lengths_keep hl r _ _ (dfs_keep (hl len) _ _ _ _ _ _ h)

theorem one_ok {G lo O g} (L : ∀ t, Level X.P st (X.T - t) (X.L.getD (X.T - t) #[]))
    (hO : ∀ t, t < O.size → (O.getD t ⟨#[], #[]⟩ : Open) = openOf X.P (X.L.getD (lo + t) #[]))
    (hg : State S.a g) (h : one X G lo O S (xE S g) (xC S g) = true) : Done X st S.a g := by
  unfold one at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3', h3o⟩, h4⟩ := h
  generalize (G.D.get! (xE S g * G.nCr + xC S g)).toNat = d at *
  generalize firstWord G d (xE S g) (xC S g) = w0 at *
  obtain ⟨hw, hs⟩ := H.solves hg h1
  rw [← hb] at hs
  have h3 : d ≤ X.T := by omega
  rw [hO _ h3o, show lo + (X.T - d - lo) = X.T - d by omega] at h4
  have o := M.openOf (X.L.getD (X.T - d) #[])
  have K : Keep X st S.a g w0 (openOf X.P (X.L.getD (X.T - d) #[])) :=
    ⟨o.1, (o.2 _ hs).imp id (H.finish hg hw hs (L d) h2 h3 hb)⟩
  have none : ∀ {R : Open}, Keep X st S.a g w0 R → R.ix.size = 0 → Done X st S.a g := fun K z => K.2.resolve_left (by
    rintro ⟨j, j1, _⟩; omega)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h4
  rcases h4 with h4 | h4
  · exact none K h4
  · exact none (lengths_keep (fun len path R K => leaf_keep H M hb L hg hw hs K) _ _ _ K) h4
end
end Megaminx
