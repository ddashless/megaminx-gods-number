import Megaminx.OpsRun
/-! # Two faces: turns, inverses and symmetries on numbers -/
namespace Megaminx.Two

theorem rankC_congr {f g : Nat → Nat} (h : ∀ i, i < 8 → f i = g i) : rankC f = rankC g := by
  have e : (Array.ofFn (n := 8) fun i => f i) = Array.ofFn (n := 8) fun i => g i := congrArg _ (funext fun i => h i i.2)
  unfold rankC; rw [e]
theorem cTurn_eq {c k} (hc : c < 44089920) (hk : k < 8) : cTurn c k < 44089920 ∧ cTurn c k = rankC (fun i => rd CM (60 * k + img c i)) ∧ cTurn (cTurn c k) (back k) = c := by
  have := below_iff.1 (checkAll_ok (by decide) cTurn_run hc) k hk
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩
theorem half {m l} (hm : m < 48) (hl : l < 60) : rd EM (60 * m + l) / 2 = rd EM (60 * m + 2 * (l / 2)) / 2 := by
  have := below_iff.1 (below_iff.1 half_run m hm) l hl
  rwa [beq_iff_eq] at this
theorem keepC {m l} (hm : m < 8) (hl : l < 24) : rd CM (60 * m + l) < 24 := by
  have := below_iff.1 keep_run m hm
  rw [Bool.and_eq_true, below_iff, below_iff] at this
  exact of_decide_eq_true (this.1 l hl)
theorem keepE {m l} (hm : m < 8) (hl : l < 18) : rd EM (60 * m + l) < 18 := by
  have := below_iff.1 keep_run m hm
  rw [Bool.and_eq_true, below_iff, below_iff] at this
  exact of_decide_eq_true (this.2 l hl)

theorem At.img {g c e} (h : At g c e) {l} (hl : l < 24) : cImg c l = follow CM g l := by
  have := corner_facelet h.i h.c (i := l / 3) (t := l % 3) (by omega) (by omega)
  rw [show 3 * (l / 3) + l % 3 = l by omega] at this
  rw [this]; rfl
theorem At.imgE {g c e} (h : At g c e) {l} (hl : l < 18) : eImg e (l / 2) = follow EM g l / 2 := (edge_facelet h.i h.e hl).1.symm
theorem At.same {g h c e} (a : At g c e) (b : At h c e) : Same g h := same_of a.i b.i a.c b.c a.e b.e
theorem At.congr {g h c e} (a : At g c e) (b : Below 12 h) (s : Same g h) : At h c e :=
  ⟨a.i.congr b s, ⟨a.c.1, fun i hi => (a.c.2 i hi).trans (s _ (by omega)).2⟩, ⟨a.e.1, fun i hi => (a.e.2 i hi).trans (by rw [(s _ (by omega)).1])⟩⟩
theorem In.at {g} (h : In g) : ∃ c e, At g c e := ⟨_, _, h, corner_rank h fun _ _ => rfl, edge_rank h fun _ _ => rfl⟩
theorem at_nil : At [] cHome eHome := ⟨In.nil, corner_rank In.nil fun _ _ => rfl, edge_rank In.nil fun i _ => by show i = 2 * i / 2; omega⟩

theorem At.turn {g c e k} (h : At g c e) (hk : k < 8) : At (g ++ [k]) (cTurn c k) (eTurn e k) := by
  have i := h.i.app (In.turn hk)
  refine ⟨i, ?_, ?_⟩
  · rw [(cTurn_eq h.c.1 hk).2.1]
    exact corner_rank i fun j hj => by rw [follow_append, follow_cons, h.c.2 j hj]; rfl
  · unfold eTurn
    refine edge_rank i fun j hj => ?_
    have l := goodE.follow_lt h.i.st.legal (l := 2 * j) (by omega)
    rw [follow_append, follow_cons, show follow EM [] (rd EM (60 * k + follow EM g (2 * j))) = rd EM (60 * k + follow EM g (2 * j)) from rfl,
      half (by omega) l, ← h.imgE (l := 2 * j) (by omega), show 2 * j / 2 = j by omega]
theorem cWord_app (c a b) : cWord c (a ++ b) = cWord (cWord c a) b := List.foldl_append _ _ _ _
theorem eWord_app (c a b) : eWord c (a ++ b) = eWord (eWord c a) b := List.foldl_append _ _ _ _
theorem At.word : ∀ {w g c e}, At g c e → Below 2 w → At (g ++ w) (cWord c w) (eWord e w)
  | [], g, c, e, h, _ => by rw [List.append_nil]; exact h
  | k :: w, g, c, e, h, b => by
    have := At.word (h.turn b.head) b.tail
    rwa [List.append_assoc] at this
theorem At.pre {g c e k} (h : At g c e) (hk : k < 8) : At (k :: g) (cPre k c) (ePre k e) := by
  have i := (In.turn hk).app h.i
  refine ⟨i, corner_rank i fun j hj => ?_, edge_rank i fun j hj => ?_⟩
  · rw [h.img (keepC hk (by omega))]; exact (follow_cons _ _ _ _).symm
  · rw [h.imgE (keepE hk (by omega))]; exact congrArg (· / 2) (follow_cons _ _ _ _).symm
theorem At.sym {S g c e} (H : IsSym S) (k18 : ∀ l, l < 18 → rd S.e l < 18) (k24 : ∀ l, l < 24 → rd S.c l < 24) (h : At g c e) :
    At (onW S g) (cSym S c) (eSym S e) := by
  have i := H.isIn h.i
  refine ⟨i, corner_rank i fun j hj => ?_, edge_rank i fun j hj => ?_⟩
  · rw [H.corner' h.i.st.legal (by omega), h.img (k24 _ (by omega))]
  · rw [H.edge' h.i.st.legal (by omega), h.imgE (k18 _ (by omega)), H.ep _ (goodE.follow_lt h.i.st.legal (H.el _ (by omega)))]

/-- A loop that looks for the one place where `p` holds. -/
theorem loop_find {p : Nat → Prop} [DecidablePred p] {v : Nat → Nat} {i d} (hi : p i) (u : ∀ j, p j → j = i) : ∀ n, i < n → loop (fun j a => if p j then v j else a) n d = v i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold loop
    split
    · next c => rw [u n c]
    · next c => exact loop_find hi u n (by rcases Nat.lt_succ_iff_lt_or_eq.1 h with a | a; exact a; exact absurd (a ▸ hi) c)
theorem undo_eq {st M q N} (G : Good st M q N) {g x y} (h : Below 12 g) (hx : x < 60) (e : follow M g x = y) : follow M (invW g) y = x := by
  rw [← e]; exact follow_invW G h hx
theorem At.inv {g c e} (h : At g c e) : At (invW g) (cInv c) (eInv e) := by
  have i := h.i.inv
  have L := h.i.st.legal
  refine ⟨i, ?_, ?_⟩
  · unfold cInv
    dsimp only
    have rA : ∀ j, j < 8 → rd (Array.ofFn (n := 8) fun i => Two.img c i) j = Two.img c j := fun j hj => rd_ofFn hj
    generalize (Array.ofFn (n := 8) fun i => Two.img c i) = A at rA
    refine corner_rank i fun s hs => ?_
    obtain ⟨j, j1, j2⟩ := h.i.corner_perm.surj hs
    have im : ∀ x, x < 8 → rd A x = follow CM g (3 * x) := fun x hx => (rA x hx).trans (h.c.2 x hx)
    have key : ∀ n, n ≤ 8 → j < n → loop (fun i a => if rd A i / 3 = s then 3 * i + (3 - rd A i % 3) % 3 else a) n 0 = 3 * j + (3 - rd A j % 3) % 3 := by
      intro n
      induction n with
      | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro h8 hn
        unfold loop
        split
        · next c =>
          rw [im n (by omega)] at c
          rw [h.i.corner_perm.inj n j (by omega) j1 (c.trans j2.symm)]
        · next c =>
          refine ih (by omega) ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hn with a | a
          · exact a
          · subst a; exact absurd ((congrArg (· / 3) (im _ j1)).trans j2) c
    rw [key 8 (Nat.le_refl _) j1, im j j1]
    refine (undo_eq goodC L (by omega) ?_).symm
    have := corner_facelet h.i h.c (i := j) (t := (3 - follow CM g (3 * j) % 3) % 3) j1 (Nat.mod_lt _ (by decide))
    rw [this, h.c.2 j j1]
    have : follow CM g (3 * j) / 3 = s := j2
    omega
  · unfold eInv
    refine edge_rank i fun s hs => ?_
    obtain ⟨j, j1, j2⟩ := h.i.edge_perm.surj hs
    have im : ∀ x, x < 9 → eImg e x = follow EM g (2 * x) / 2 := fun x hx => h.e.2 x hx
    have key : ∀ n, n ≤ 9 → j < n → loop (fun i a => if eImg e i = s then i else a) n 0 = j := by
      intro n
      induction n with
      | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro h8 hn
        unfold loop
        split
        · next c =>
          rw [im n (by omega)] at c
          exact h.i.edge_perm.inj n j (by omega) j1 (c.trans j2.symm)
        · next c =>
          refine ih (by omega) ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hn with a | a
          · exact a
          · subst a; exact absurd ((im _ j1).trans j2) c
    rw [key 9 (Nat.le_refl _) j1]
    -- one of the two sides of the edge comes from side `2 j`, the other from side `2 j + 1`
    have L' := invW_below L
    have a := undo_eq goodE L (x := 2 * j) (by omega) rfl
    have f := goodE.follow_lt L (l := 2 * j) (by omega)
    have j2 : follow EM g (2 * j) / 2 = s := j2
    by_cases o : follow EM g (2 * j) = 2 * s
    · rw [o] at a; rw [a]; omega
    · have n := goodE.follow_nxt L' f
      rw [a, show nxt 2 (follow EM g (2 * j)) = 2 * s by unfold nxt; omega] at n
      rw [n]; unfold nxt; omega
end Megaminx.Two
