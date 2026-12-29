import Megaminx.Digits
/-! # The search programs are sound -/
namespace Megaminx

/-- `g` only involves pieces that the faces `0 .. a - 1` can move. -/
structure State (a : Nat) (g : List Nat) : Prop where
  legal : Below 12 g
  edge : Fixed EM 2 nEdge a g
  corner : Fixed CM 3 nCorner a g
theorem State.append {a g u} (ha : a < 13) (h : State a g) (hu : Below a u) : State a (g ++ u) :=
  ⟨h.legal.append (hu.mono (by omega)), goodE.fixed_append ha h.edge hu, goodC.fixed_append ha h.corner hu⟩

/-- Place of the last corner that is tracked, and of the one before it. -/
def k0 (a : Nat) (g : List Nat) : Nat := follow CM g (3 * nCorner a - 3)
def k1 (P : Space) (g : List Nat) : Nat := if P.two then follow CM g (3 * nCorner P.a - 6) else 0

/-- What a space has to satisfy: `st` gives the row of a position. -/
structure Model (P : Space) (st : List Nat → Nat) : Prop where
  a : P.a < 13
  nC : P.nC = 3 * nCorner P.a
  two : 2 ≤ nCorner P.a
  n1 : P.n1 = if P.two then P.nC else 1
  lt : ∀ g, State P.a g → st g < P.nRow
  ok : ∀ g, State P.a g → P.ok (st g) = true
  row : ∀ f g h, State P.a g → State P.a h → (∀ l, l < 60 → f (follow EM g l) = follow EM h l) → P.row f (st g) = st h
  act : ∀ f r, r < P.nRow → P.act (P.prep f) r = P.row f r

section
variable {P : Space} {st : List Nat → Nat} (M : Model P st)

def cell (P : Space) (st : List Nat → Nat) (g : List Nat) : Nat := st g * P.n1 + k1 P g
def Has (P : Space) (st : List Nat → Nat) (B : Array Nat) (g : List Nat) : Prop := (rd B (cell P st g)).testBit (k0 P.a g) = true
def Home (P : Space) (st : List Nat → Nat) (g : List Nat) : Prop :=
  st g = P.home ∧ k0 P.a g = 3 * nCorner P.a - 3 ∧ (P.two = true → k1 P g = 3 * nCorner P.a - 6)

theorem Model.c60 : 3 * nCorner P.a ≤ 60 := goodC.le _ M.a
theorem Model.k0_lt {g} (h : State P.a g) : k0 P.a g < P.nC := by
  have := M.two; have := M.c60
  rw [M.nC]; exact goodC.fixed_lt h.legal h.corner (by omega) (by omega)
theorem Model.k1_lt {g} (h : State P.a g) : k1 P g < P.n1 := by
  have := M.two; have := M.c60
  unfold k1; rw [M.n1]
  split
  · rw [M.nC]; exact goodC.fixed_lt h.legal h.corner (by omega) (by omega)
  · decide
theorem Model.cell_lt {g} (h : State P.a g) : cell P st g < P.nRow * P.n1 := by
  calc st g * P.n1 + k1 P g < st g * P.n1 + P.n1 := Nat.add_lt_add_left (M.k1_lt h) _
    _ = (st g + 1) * P.n1 := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (M.lt g h)
theorem Model.cell_div {g} (h : State P.a g) : cell P st g / P.n1 = st g := by
  have := M.k1_lt h
  unfold cell; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.add_zero]
theorem Model.cell_mod {g} (h : State P.a g) : cell P st g % P.n1 = k1 P g := by
  unfold cell; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (M.k1_lt h)]
theorem Model.k_ne {g} (h : State P.a g) (t : P.two = true) : k0 P.a g / 3 ≠ k1 P g / 3 := by
  have t2 := M.two; have := M.c60
  unfold k0 k1; rw [if_pos t]
  intro e
  -- otherwise two facelets of the first corner coincide with facelets of the second
  have l0 : 3 * nCorner P.a - 3 < 60 := by omega
  have l1 : 3 * nCorner P.a - 6 < 60 := by omega
  have i0 := goodC.follow_nxt h.legal l1
  have b : nxt 3 (3 * nCorner P.a - 6) < 60 := by unfold nxt; omega
  have i1 := goodC.follow_nxt h.legal b
  have b' : nxt 3 (nxt 3 (3 * nCorner P.a - 6)) < 60 := by unfold nxt; omega
  rw [i0] at i1
  have inj := fun {l'} (hl' : l' < 60) (q : follow CM g (3 * nCorner P.a - 3) = follow CM g l') => goodC.follow_inj h.legal l0 hl' q
  generalize hv : follow CM g (3 * nCorner P.a - 6) = v at *
  generalize follow CM g (3 * nCorner P.a - 3) = u at *
  have : u = v ∨ u = nxt 3 v ∨ u = nxt 3 (nxt 3 v) := by unfold nxt; omega
  rcases this with q | q | q
  · have := inj l1 (q.trans hv.symm); omega
  · have := inj b (q.trans i0.symm); unfold nxt at this; omega
  · have := inj b' (q.trans i1.symm); unfold nxt at this; omega

theorem Model.valid {g} (h : State P.a g) : (valid P (st g) (k1 P g)).testBit (k0 P.a g) = true := by
  unfold Megaminx.valid
  rw [if_pos (M.ok g h)]
  have a := M.k0_lt h
  split
  · next t =>
    have c := M.k_ne h t
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true a, Nat.testBit_shiftLeft]
    have : (decide (k0 P.a g ≥ 3 * (k1 P g / 3)) && Nat.testBit 7 (k0 P.a g - 3 * (k1 P g / 3))) = false := by
      by_cases q : k0 P.a g ≥ 3 * (k1 P g / 3)
      · rw [Nat.testBit_lt_two_pow, Bool.and_false]
        calc 7 < 2 ^ 3 := by decide
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
      · rw [decide_eq_false q, Bool.false_and]
    rw [this]; rfl
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true a]

/-- The bits of a level belong to positions that at most `t` turns bring home. -/
def Level (P : Space) (st : List Nat → Nat) (t : Nat) (B : Array Nat) : Prop :=
  ∀ g, State P.a g → Has P st B g → ∃ u, Below P.a u ∧ u.length ≤ t ∧ Home P st (g ++ u)

theorem Model.start : Level P st 0 (start P) := by
  intro g h b
  refine ⟨[], Below.nil, Nat.le_refl _, ?_⟩
  rw [List.append_nil]
  unfold Has at b
  have t2 := M.two; have nC := M.nC
  have c := M.cell_lt h
  have d := M.cell_div h; have m := M.cell_mod h
  unfold Megaminx.start at b
  dsimp only at b
  rw [rd_buildA c] at b
  by_cases e : cell P st g = P.home * P.n1 + (if P.two = true then P.nC - 6 else 0)
  · rw [if_pos e, testBit_one_shift] at b
    have b := of_decide_eq_true b
    have lt : (if P.two = true then P.nC - 6 else 0) < P.n1 := by rw [M.n1]; split <;> omega
    rw [e] at d m
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero] at d
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt] at m
    refine ⟨d.symm, by omega, fun t => ?_⟩
    rw [← m, if_pos t]; omega
  · rw [if_neg e, Nat.zero_testBit] at b; exact absurd b (by decide)

theorem getD_ofFn {α : Type} {n : Nat} {f : Fin n → α} {i d} (h : i < n) : (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)

theorem follow_one {T m g l} : follow T (g ++ [m]) l = rd T (60 * m + follow T g l) := by rw [follow_append]; rfl
theorem Model.k1_snoc {g m} (f : Nat → Nat) (hf : ∀ l, l < 60 → f (follow CM g l) = follow CM (g ++ m) l) :
    (if P.two then f (k1 P g) else 0) = k1 P (g ++ m) := by
  have := M.c60; have := M.two
  unfold k1
  split
  · exact hf _ (by omega)
  · rfl

theorem Model.spread {t B} (L : Level P st t B) : Level P st (t + 1) (spread P B) := by
  intro g h b
  unfold Has at b
  have c := M.cell_lt h
  unfold Megaminx.spread at b
  dsimp only at b
  rw [rd_buildA c, M.cell_div h, M.cell_mod h] at b
  have old : (rd B (cell P st g)).testBit (k0 P.a g) = true → ∃ u, Below P.a u ∧ u.length ≤ t + 1 ∧ Home P st (g ++ u) := fun b =>
    let ⟨u, a1, a2, a3⟩ := L g h b; ⟨u, a1, Nat.le_succ_of_le a2, a3⟩
  split at b
  · exact old b
  · have key : ∀ n x, n ≤ 4 * P.a → (Megaminx.spread.go P B (Array.ofFn (n := 4 * P.a) fun m => P.prep fun i => rd EM (60 * m.val + i))
        (Array.ofFn (n := 4 * P.a) fun m => pullTab (fun i => rd CM (60 * m.val + i)) P.nC) (st g) (k1 P g) n x).testBit (k0 P.a g) = true →
        x.testBit (k0 P.a g) = true ∨ ∃ m, m < 4 * P.a ∧ Has P st B (g ++ [m]) := by
      intro n
      induction n with
      | zero => intro x _ b; exact Or.inl b
      | succ m ih =>
        intro x hm b
        unfold Megaminx.spread.go at b
        rcases ih _ (by omega) b with b | b
        · have hs : State P.a (g ++ [m]) := h.append M.a (fun x hx => by rw [List.mem_singleton.1 hx]; omega)
          rw [getD_ofFn (show m < 4 * P.a by omega), getD_ofFn (show m < 4 * P.a by omega), M.act _ _ (M.lt g h),
            M.row _ g _ h hs (fun l _ => follow_one.symm)] at b
          have e := M.k1_snoc (g := g) (m := [m]) (fun l => rd CM (60 * m + l)) (fun l _ => follow_one.symm)
          simp only [e] at b
          split at b
          · exact Or.inl b
          · rcases pull_sound' b with b | b
            · exact Or.inl b
            · right
              refine ⟨m, by omega, ?_⟩
              unfold Has cell
              have : k0 P.a (g ++ [m]) = rd CM (60 * m + k0 P.a g) := follow_one
              rw [this]; exact b.2
        · exact Or.inr b
    rcases key _ _ (Nat.le_refl _) b with b | ⟨m, hm, b⟩
    · exact old b
    · have hb : Below P.a [m] := fun x hx => by rw [List.mem_singleton.1 hx]; exact hm
      obtain ⟨u, a1, a2, a3⟩ := L _ (h.append M.a hb) b
      refine ⟨m :: u, hb.append a1, Nat.succ_le_succ a2, ?_⟩
      rw [show g ++ m :: u = g ++ [m] ++ u by simp]; exact a3

/-! ## Lists of open positions -/

structure Open.OK (R : Open) : Prop where
  size : R.ix.size = R.w.size
/-- Bit `b` of word `i` is on the list. -/
def Open.In (R : Open) (i b : Nat) : Prop := ∃ j, j < R.ix.size ∧ rd R.ix j = i ∧ (rd R.w j).testBit b = true
def Open.push (R : Open) (i x : Nat) : Open := if x = 0 then R else ⟨R.ix.push i, R.w.push x⟩
theorem Open.push_ok {R : Open} (h : R.OK) (i x) : (R.push i x).OK := by
  unfold Open.push; split
  · exact h
  · exact ⟨by show (R.ix.push i).size = (R.w.push x).size; rw [Array.size_push, Array.size_push, h.size]⟩
theorem Open.push_old {R : Open} (h : R.OK) (i x) {i' b} (a : R.In i' b) : (R.push i x).In i' b := by
  unfold Open.push; split
  · exact a
  · obtain ⟨j, j1, j2, j3⟩ := a
    have := h.size
    refine ⟨j, ?_, ?_, ?_⟩
    · show j < (R.ix.push i).size; rw [Array.size_push]; omega
    · show rd (R.ix.push i) j = _; rw [rd_push, if_neg (by omega)]; exact j2
    · show (rd (R.w.push x) j).testBit b = _; rw [rd_push, if_neg (by omega)]; exact j3
theorem Open.push_new {R : Open} (h : R.OK) (i x) {b} (a : x.testBit b = true) : (R.push i x).In i b := by
  unfold Open.push; split
  · next z => rw [z, Nat.zero_testBit] at a; exact absurd a (by decide)
  · have := h.size
    refine ⟨R.ix.size, ?_, ?_, ?_⟩
    · show _ < (R.ix.push i).size; rw [Array.size_push]; omega
    · show rd (R.ix.push i) _ = _; rw [rd_push, if_pos rfl]
    · show (rd (R.w.push x) _).testBit b = _; rw [rd_push, if_pos h.size]; exact a

theorem openGo_ok (P : Space) (B : Array Nat) : ∀ (r i : Nat) (R : Open), R.OK → (openOf.go P B r i R).OK ∧
    (∀ i' b, R.In i' b → (openOf.go P B r i R).In i' b) ∧
    ∀ i', i ≤ i' → i' < i + r → ∀ b, (valid P (i' / P.n1) (i' % P.n1) ^^^ rd B i').testBit b = true → (openOf.go P B r i R).In i' b
  | 0, i, R, h => ⟨h, fun _ _ a => a, fun i' _ _ => by omega⟩
  | r + 1, i, R, h => by
    have e : openOf.go P B (r + 1) i R = openOf.go P B r (i + 1) (R.push i (valid P (i / P.n1) (i % P.n1) ^^^ rd B i)) := by
      cases R; rfl
    rw [e]
    obtain ⟨a1, a2, a3⟩ := openGo_ok P B r (i + 1) _ (R.push_ok h i (valid P (i / P.n1) (i % P.n1) ^^^ rd B i))
    refine ⟨a1, fun i' b q => a2 _ _ (R.push_old h _ _ q), fun i' l1 l2 b hb => ?_⟩
    by_cases q : i' = i
    · subst q; exact a2 _ _ (R.push_new h _ _ hb)
    · exact a3 i' (by omega) (by omega) b hb

theorem empty_ok : (⟨#[], #[]⟩ : Open).OK := ⟨rfl⟩
def InS (P : Space) (st : List Nat → Nat) (R : Open) (g : List Nat) : Prop := R.In (cell P st g) (k0 P.a g)

theorem Model.openOf (B : Array Nat) : (openOf P B).OK ∧ ∀ g, State P.a g → InS P st (openOf P B) g ∨ Has P st B g := by
  obtain ⟨a1, _, a3⟩ := openGo_ok P B (P.nRow * P.n1) 0 ⟨#[], #[]⟩ empty_ok
  refine ⟨a1, fun g h => ?_⟩
  by_cases q : Has P st B g
  · exact Or.inr q
  · left
    have c := M.cell_lt h
    apply a3 _ (Nat.zero_le _) (by omega)
    rw [M.cell_div h, M.cell_mod h, Nat.testBit_xor, M.valid h, (Bool.not_eq_true _).mp q]; rfl

theorem keepBig_ok (P : Space) (B fe fc : Array Nat) (n : Nat) (ix w : Array Nat) : ∀ (r j e0 b0 : Nat) (R : Open), b0 = P.act fe e0 * P.n1 → R.OK →
    (keepBig P B fe fc (pullTab (rd fc) n) ix w r j e0 b0 R).OK ∧
    (∀ i' b, R.In i' b → (keepBig P B fe fc (pullTab (rd fc) n) ix w r j e0 b0 R).In i' b) ∧
    ∀ j', j ≤ j' → j' < j + r → ∀ b, (rd w j').testBit b = true → (keepBig P B fe fc (pullTab (rd fc) n) ix w r j e0 b0 R).In (rd ix j') b ∨
      (rd B (P.act fe (rd ix j' / P.n1) * P.n1 + (if P.two then rd fc (rd ix j' % P.n1) else 0))).testBit (rd fc b) = true
  | 0, j, _, _, R, _, h => ⟨h, fun _ _ a => a, fun i' _ _ => by omega⟩
  | r + 1, j, e0, b0, R, hb, h => by
    have cache : (if rd ix j / P.n1 = e0 then b0 else P.act fe (rd ix j / P.n1) * P.n1) = P.act fe (rd ix j / P.n1) * P.n1 := by
      split
      · next q => rw [q, hb]
      · rfl
    let u := rd B (P.act fe (rd ix j / P.n1) * P.n1 + (if P.two then rd fc (rd ix j % P.n1) else 0))
    let y := if u = 0 then rd w j else rd w j &&& (rd w j ^^^ pull (pullTab (rd fc) n) 10 0 u 0)
    have e : keepBig P B fe fc (pullTab (rd fc) n) ix w (r + 1) j e0 b0 R =
        keepBig P B fe fc (pullTab (rd fc) n) ix w r (j + 1) (rd ix j / P.n1) (P.act fe (rd ix j / P.n1) * P.n1) (R.push (rd ix j) y) := by
      cases R
      conv => lhs; unfold keepBig
      dsimp only
      rw [cache]; rfl
    rw [e]
    obtain ⟨a1, a2, a3⟩ := keepBig_ok P B fe fc n ix w r (j + 1) (rd ix j / P.n1) _ _ rfl (R.push_ok h (rd ix j) y)
    refine ⟨a1, fun i' b q => a2 _ _ (R.push_old h _ _ q), fun j' l1 l2 b hx => ?_⟩
    by_cases q : j' = j
    · subst q
      by_cases p : u.testBit (rd fc b) = true
      · exact Or.inr p
      · left
        apply a2; apply R.push_new h
        show (if u = 0 then rd w j' else _).testBit b = true
        split
        · exact hx
        · rw [Nat.testBit_and, Nat.testBit_xor, hx]
          have : (pull (pullTab (rd fc) n) 10 0 u 0).testBit b = false := (Bool.not_eq_true _).mp fun c => p (pull_sound c).2
          rw [this]; rfl
    · exact a3 j' (by omega) (by omega) b hx

theorem keepSmall_ok (P : Space) (B : Array Nat) (fe fc : Nat → Nat) (ix w : Array Nat) : ∀ (r j : Nat) (R : Open), R.OK →
    (keepSmall P B fe fc ix w r j R).OK ∧
    (∀ i' b, R.In i' b → (keepSmall P B fe fc ix w r j R).In i' b) ∧
    ∀ j', j ≤ j' → j' < j + r → ∀ b, (rd w j').testBit b = true → (keepSmall P B fe fc ix w r j R).In (rd ix j') b ∨
      (rd B (P.row fe (rd ix j' / P.n1) * P.n1 + (if P.two then fc (rd ix j' % P.n1) else 0))).testBit (fc b) = true
  | 0, j, R, h => ⟨h, fun _ _ a => a, fun i' _ _ => by omega⟩
  | r + 1, j, R, h => by
    let u := rd B (P.row fe (rd ix j / P.n1) * P.n1 + (if P.two then fc (rd ix j % P.n1) else 0))
    let y := clearBits fc u 64 (rd w j) (rd w j)
    have e : keepSmall P B fe fc ix w (r + 1) j R = keepSmall P B fe fc ix w r (j + 1) (R.push (rd ix j) y) := by cases R; rfl
    rw [e]
    obtain ⟨a1, a2, a3⟩ := keepSmall_ok P B fe fc ix w r (j + 1) _ (R.push_ok h (rd ix j) y)
    refine ⟨a1, fun i' b q => a2 _ _ (R.push_old h _ _ q), fun j' l1 l2 b hx => ?_⟩
    by_cases q : j' = j
    · subst q
      rcases clearBits_sound fc u b 64 (rd w j') (rd w j') hx with p | p
      · exact Or.inl (a2 _ _ (R.push_new h _ _ p))
      · exact Or.inr p
    · exact a3 j' (by omega) (by omega) b hx
end
end Megaminx
