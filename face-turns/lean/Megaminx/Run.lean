import Megaminx.Flip
/-! # From a finished search to a theorem -/
namespace Megaminx

theorem same_corner {g x y} (h : Below 12 g) (hx : 3 * x < 60) (hy : 3 * y < 60) (e : follow CM g (3 * x) / 3 = follow CM g (3 * y) / 3) : x = y := by
  have p := goodC.follow_nxt h hx
  have hx1 : 3 * x + 1 < 60 := by omega
  have p' := goodC.follow_nxt h hx1
  rw [show nxt 3 (3 * x) = 3 * x + 1 by unfold nxt; omega] at p
  rw [show nxt 3 (3 * x + 1) = 3 * x + 2 by unfold nxt; omega, p] at p'
  have : follow CM g (3 * y) = follow CM g (3 * x) ∨ follow CM g (3 * y) = nxt 3 (follow CM g (3 * x)) ∨
      follow CM g (3 * y) = nxt 3 (nxt 3 (follow CM g (3 * x))) := by unfold nxt; omega
  rcases this with q | q | q
  · have := goodC.follow_inj h hy hx q; omega
  · have := goodC.follow_inj h hy hx1 (q.trans p.symm); omega
  · have := goodC.follow_inj h hy (by omega) (q.trans p'.symm); omega

section
variable {S : Stage} (H : StageOK S)
theorem StageOK.distinctE {g} (h : State S.a g) : distinct 2 S.nE S.kE (xE S g) [] = true := by
  have := H.kE; have := H.e; have := goodE.le _ H.a
  apply distinct_idx (H.digitE h)
  · intro i j hi hj e
    have := same_edge h.legal (x := nEdge S.b + i) (y := nEdge S.b + j) (by omega) (by omega) e
    omega
  · intro j _; rfl
theorem StageOK.distinctC {g} (h : State S.a g) : distinct 3 S.nC S.kC (xC S g) [] = true := by
  have := H.kC; have := H.c; have := goodC.le _ H.a
  apply distinct_idx (H.digitC h)
  · intro i j hi hj e
    have := same_corner h.legal (x := nCorner S.b + i) (y := nCorner S.b + j) (by omega) (by omega) e
    omega
  · intro j _; rfl

variable {P : Space} {st : List Nat → Nat} (M : Model P st)
theorem Level.up {t t' B} (h : Level P st t B) (l : t ≤ t') : Level P st t' B := fun g a b =>
  let ⟨u, u1, u2, u3⟩ := h g a b; ⟨u, u1, Nat.le_trans u2 l, u3⟩
theorem Level.empty {t} : Level P st t #[] := fun g _ b => by
  unfold Has at b; rw [rd_ge (A := #[]) (Nat.zero_le _), Nat.zero_testBit] at b; exact absurd b (by decide)

theorem getD_push {α : Type} (A : Array α) (x d : α) (i) : (A.push x).getD i d = if i = A.size then x else A.getD i d := by
  simp only [Array.getD, Array.size_push]
  by_cases h : i < A.size
  · rw [dif_pos (Nat.lt_succ_of_lt h), dif_pos h, if_neg (Nat.ne_of_lt h)]
    exact Array.get_push_lt A x i h
  · by_cases e : i = A.size
    · subst e
      rw [dif_pos (Nat.lt_succ_self _), if_pos rfl]
      exact Array.get_push_eq A x
    · rw [dif_neg (by omega), dif_neg h, if_neg e]

def AllLevels (P : Space) (st : List Nat → Nat) (L : Array (Array Nat)) : Prop := ∀ t, Level P st t (L.getD t #[])
theorem AllLevels.push {L : Array (Array Nat)} {B} (h : AllLevels P st L) (b : Level P st L.size B) : AllLevels P st (L.push B) := fun t => by
  rw [getD_push]; split
  · next e => rw [e]; exact b
  · exact h t
theorem levels_ok (lo) : ∀ n t B L, L.size = t → Level P st t B → AllLevels P st L →
    AllLevels P st (levels P lo n t B L) ∧ (levels P lo n t B L).size = t + n + 1
  | 0, t, B, L, s, b, h => ⟨h.push (s ▸ b), by show (L.push B).size = _; rw [Array.size_push, s]⟩
  | n + 1, t, B, L, s, b, h => by
    unfold levels
    have := levels_ok lo n (t + 1) (spread P B) (L.push (if t < lo then #[] else B)) (by rw [Array.size_push, s]) (M.spread b)
      (h.push (by split; exact Level.empty; exact s ▸ b))
    exact ⟨this.1, by rw [this.2]; omega⟩
theorem padTo_ok {B s} (b : Level P st s B) : ∀ n L, s ≤ L.size → AllLevels P st L → AllLevels P st (padTo B n L)
  | 0, _, _, h => h
  | n + 1, L, s', h => padTo_ok b n _ (by rw [Array.size_push]; omega) (h.push (b.up s'))

/-- All parts of a search together. -/
theorem search_ok {T m lo K} (K0 : 0 < K) (hb : P.a = S.b) (h : ∀ k, k < K → search S P T m lo K k = true) {g} (hg : State S.a g) :
    ∃ v, Below S.a v ∧ v.length ≤ T ∧ State P.a (g ++ v) ∧ Home P st (g ++ v) := by
  have h := h _ (Nat.mod_lt (xE S g) K0)
  unfold search at h
  dsimp only [Runtime.markPersistent] at h
  obtain ⟨l1, l2⟩ := levels_ok M lo m 0 (start P) #[] rfl M.start (fun t => by exact Level.empty)
  have l3 := padTo_ok (l1 m) (T - m) _ (by rw [l2]; omega) l1
  generalize padTo ((levels P lo m 0 (start P) #[]).getD m #[]) (T - m) (levels P lo m 0 (start P) #[]) = L at *
  rw [List.all_eq_true] at h
  have z : ∀ n i, i < n → i ∈ List.range n := by
    intro n i hi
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
  have h := h _ (List.mem_map_of_mem _ (z 256 (xE S g / K % 256) (Nat.mod_lt _ (by decide))))
  have h := below_iff.1 h (xE S g) (idx_lt (H.digitE hg))
  simp only [H.distinctE hg, bne_self_eq_false, Bool.not_true, Bool.false_or] at h
  have h := below_iff.1 h (xC S g) (idx_lt (H.digitC hg))
  simp only [H.distinctC hg, Bool.not_true, Bool.false_or] at h
  refine one_ok H (X := ⟨P, L, T, 64⟩) M hb (fun t => l3 _) (fun t ht => ?_) hg h
  unfold opens at ht ⊢
  rw [Array.size_ofFn] at ht
  rw [getD_ofFn ht]
end

/-- A joined search from the faces below `a` over the faces below `b` to the faces below `c`. -/
theorem plain_search {a b c T m lo K} (H1 : StageOK (mkStage a b)) (H2 : StageOK (mkStage b c)) (k : (mkStage b c).kC = 1 ∨ (mkStage b c).kC = 2)
    (two : 2 ≤ nCorner b) (K0 : 0 < K)
    (h : ∀ k, k < K → search (mkStage a b) (plain (mkStage b c)) T m lo K k = true) {g} (hg : State a g) :
    ∃ v, Below a v ∧ v.length ≤ T ∧ State c (g ++ v) := by
  have pos : 0 < (mkStage b c).nE := by have := H2.nE; have := H2.e; omega
  obtain ⟨v, v1, v2, v3, v4⟩ := search_ok H1 (plain_model H2 k two pos) K0 rfl h hg
  exact ⟨v, v1, v2, plain_home H2 k two v3 v4⟩
theorem flip_search {T m lo K} (H1 : StageOK (mkStage 4 3)) (K0 : 0 < K)
    (h : ∀ k, k < K → search (mkStage 4 3) flipSpace T m lo K k = true) {g} (hg : State 4 g) :
    ∃ v, Below 4 v ∧ v.length ≤ T ∧ State 2 (g ++ v) ∧ Unflipped (g ++ v) := by
  obtain ⟨v, v1, v2, v3, v4⟩ := search_ok H1 flip_model K0 rfl h hg
  exact ⟨v, v1, v2, flip_home v3 v4⟩
end Megaminx
