import Megaminx.Rows
/-! # Two faces: every marked bit of a row is a short word -/
namespace Megaminx.Two

theorem half_word : ∀ {w l}, Below 12 w → l < 60 → follow EM w l / 2 = follow EM w (2 * (l / 2)) / 2
  | [], l, _, _ => by show l / 2 = 2 * (l / 2) / 2; omega
  | m :: w, l, b, hl => by
    have h1 := goodE.lt m l b.head hl
    have h2 := goodE.lt m (2 * (l / 2)) b.head (by omega)
    rw [follow_cons, follow_cons, half_word b.tail h1, half_word b.tail h2, half b.head hl]
theorem keep_word : ∀ {w l}, Below 2 w → l < 18 → follow EM w l < 18
  | [], _, _, h => h
  | m :: w, l, b, h => by rw [follow_cons]; exact keep_word b.tail (keepE b.head h)

/-- What a word does to places. -/
def pl (w : List Nat) (p : Nat) : Nat := follow EM w (2 * p) / 2
theorem pl_lt {w p} (h : Below 2 w) (hp : p < 9) : pl w p < 9 := by
  have := keep_word (l := 2 * p) h (by omega); unfold pl; omega
theorem pl_app {u w p} (hu : Below 2 u) (hw : Below 2 w) (hp : p < 9) : pl (u ++ w) p = pl w (pl u p) := by
  have := keep_word (l := 2 * p) hu (by omega)
  unfold pl; rw [follow_append, half_word (two12 hw) (by omega)]
/-- `q` is the table of a word. -/
def IsPl (q : Nat → Nat) (w : List Nat) : Prop :=
  (∀ a b c, a < 9 → b < 9 → c < 9 → q (a * 81 + b * 9 + c) = pl w a * 81 + pl w b * 9 + pl w c) ∧ ∀ p, p < 9 → q (729 + p) = 729 + pl w p
theorem undo_pl (w) : IsPl (undo w) (invW w) := by
  refine ⟨fun a b c ha hb hc => ?_, fun p hp => ?_⟩
  · unfold undo
    dsimp only
    rw [if_pos (by omega), show (a * 81 + b * 9 + c) / 81 = a by omega, show (a * 81 + b * 9 + c) / 9 % 9 = b by omega, show (a * 81 + b * 9 + c) % 9 = c by omega]
    rfl
  · unfold undo
    dsimp only
    rw [if_neg (by omega), show 729 + p - 729 = p by omega]; rfl
theorem IsPl.comp {q r : Nat → Nat} {u w} (hu : Below 2 u) (hw : Below 2 w) (a : IsPl q u) (b : IsPl r w) : IsPl (fun t => r (q t)) (u ++ w) :=
  ⟨fun x y z hx hy hz => by
      dsimp only
      rw [a.1 x y z hx hy hz, b.1 _ _ _ (pl_lt hu hx) (pl_lt hu hy) (pl_lt hu hz), pl_app hu hw hx, pl_app hu hw hy, pl_app hu hw hz],
    fun p hp => by dsimp only; rw [a.2 p hp, b.2 _ (pl_lt hu hp), pl_app hu hw hp]⟩
theorem IsPl.congr {q r : Nat → Nat} {w} (h : ∀ t, t < 738 → q t = r t) (a : IsPl r w) : IsPl q w :=
  ⟨fun x y z hx hy hz => by rw [h _ (by omega)]; exact a.1 x y z hx hy hz, fun p hp => by rw [h _ (by omega)]; exact a.2 p hp⟩

/-! ## Words from the end -/
def BackW (w : List Nat) : Prop := Below 2 w ∧ (w.length ≤ 11 ∨ (w.length ≤ 12 ∧ w.getD 0 9 < 4))
theorem BackW.split {w} (h : BackW w) : ∃ a u, Below 2 u ∧ u.length ≤ 11 ∧ w = pw a ++ u := by
  obtain ⟨b, h | ⟨l, m⟩⟩ := h
  · exact ⟨0, w, b, h, rfl⟩
  · match w, b, l, m with
    | [], _, _, m => exact absurd m (by decide)
    | k :: w, b, l, m =>
      have m : k < 4 := m
      refine ⟨k + 1, w, b.tail, Nat.le_of_succ_le_succ l, ?_⟩
      unfold pw; rw [if_neg (by omega), show (k + 1) % 5 - 1 = k by omega]; rfl
def BackOK (B : Back) : Prop := ∀ c, c < 44089920 → ∀ i, i < rd B.st (c + 1) - rd B.st c →
  ∃ w, BackW w ∧ cWord cHome w = c ∧ packE (eWord eHome w) = rd B.v (rd B.st c + i)
theorem back_ok {B} (h : backOK B = true) : BackOK B := fun c hc i hi => by
  have := below_iff.1 (checkAll_ok (by decide) h hc) i hi
  dsimp only at this
  generalize unword 12 (rd B.w (rd B.st c + i)) [] = w at this
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := this
  exact ⟨w, ⟨fun m hm => of_decide_eq_true (a m hm), b⟩, d, e⟩

theorem cWord_cons (c k w) : cWord c (k :: w) = cWord (cTurn c k) w := by unfold cWord; rw [List.foldl_cons]
theorem cWord_nil (c) : cWord c [] = c := by unfold cWord; rw [List.foldl_nil]
theorem cWord_lt : ∀ {v c}, c < 44089920 → Below 2 v → cWord c v < 44089920
  | [], c, h, _ => by rw [cWord_nil]; exact h
  | k :: v, c, h, b => by rw [cWord_cons]; exact cWord_lt (v := v) (cTurn_eq h b.head).1 b.tail
theorem cWord_back : ∀ {v c}, c < 44089920 → Below 2 v → cWord (cWord c v) (invW v) = c
  | [], c, _, _ => by rw [show invW [] = [] from rfl, cWord_nil, cWord_nil]
  | k :: v, c, h, b => by
    have k8 := b.head
    rw [invW_cons, cWord_app, cWord_cons, cWord_cons, cWord_nil, cWord_back (cTurn_eq h k8).1 b.tail, (cTurn_eq h k8).2.2]

/-- Every marked bit is a position with at most 19 turns between two turns of face 0. -/
def RowOK (c : Nat) (R : ByteArray) : Prop := ∀ x, bit R x = true → ∃ g, At g c x ∧ S 19 g

theorem mark_ok {c v w q} (hc : c < 44089920) (hv : Below 2 v) (hw : BackW w) (e : cWord cHome w = cWord c v) (hq : IsPl q (invW v))
    (hS : ∀ w, BackW w → S 19 (w ++ invW v)) {z} (hz : packE (eWord eHome w) = z) :
    ∃ g, At g c (pick (rd T9 (q (z % 1024) * 729 + q (z / 1024 % 1024))) (q (729 + z / 1048576) - 729)) ∧ S 19 g := by
  refine ⟨w ++ invW v, ?_, hS w hw⟩
  have a := at_nil.word hw.1
  rw [List.nil_append, e] at a
  have hv' := invW_below hv
  have b := a.word hv'
  rw [cWord_back hc hv] at b
  refine ⟨b.i, b.c, ?_⟩
  have im : ∀ i, i < 9 → eImg (eWord eHome w) i = pl w i := fun i hi => a.e.2 i hi
  have L : ∀ i, i < 9 → pl w i < 9 := fun i hi => pl_lt hw.1 hi
  have E : EdgeIs (w ++ invW v) (rankE fun i => pl (invW v) (pl w i)) := edge_rank b.i fun i hi => (pl_app hw.1 hv' hi).symm
  have z1 : z = (pl w 0 * 81 + pl w 1 * 9 + pl w 2) + 1024 * (pl w 3 * 81 + pl w 4 * 9 + pl w 5) + 1048576 * pl w 6 := by
    rw [← hz]; unfold packE; rw [im 0 (by decide), im 1 (by decide), im 2 (by decide), im 3 (by decide), im 4 (by decide), im 5 (by decide), im 6 (by decide)]
  have l0 := L 0 (by decide); have l1 := L 1 (by decide); have l2 := L 2 (by decide); have l3 := L 3 (by decide)
  have l4 := L 4 (by decide); have l5 := L 5 (by decide); have l6 := L 6 (by decide)
  have dig : ∀ a b c : Nat, a < 729 → b < 729 → (a + 1024 * b + 1048576 * c) % 1024 = a ∧ (a + 1024 * b + 1048576 * c) / 1024 % 1024 = b ∧
      (a + 1024 * b + 1048576 * c) / 1048576 = c := fun a b c ha hb => by
    have : (a + 1024 * b + 1048576 * c) / 1024 = b + 1024 * c := by omega
    refine ⟨by omega, by rw [this]; omega, by omega⟩
  have dg := dig _ _ (pl w 6) (show pl w 0 * 81 + pl w 1 * 9 + pl w 2 < 729 by omega) (show pl w 3 * 81 + pl w 4 * 9 + pl w 5 < 729 by omega)
  rw [← z1] at dg
  rw [show z % 1024 = pl w 0 * 81 + pl w 1 * 9 + pl w 2 from dg.1, show z / 1024 % 1024 = pl w 3 * 81 + pl w 4 * 9 + pl w 5 from dg.2.1,
    show z / 1048576 = pl w 6 from dg.2.2, hq.1 _ _ _ l0 l1 l2, hq.1 _ _ _ l3 l4 l5, hq.2 _ l6, Nat.add_sub_cancel_left]
  have k : key 9 (fun i => pl (invW v) (pl w i)) = (pl (invW v) (pl w 0) * 81 + pl (invW v) (pl w 1) * 9 + pl (invW v) (pl w 2)) * 729 +
      (pl (invW v) (pl w 3) * 81 + pl (invW v) (pl w 4) * 9 + pl (invW v) (pl w 5)) := by
    simp only [key, idx]; omega
  unfold rankE at E
  rwa [k] at E

theorem marks_ok {B q c} : ∀ r j R, (∀ i, i < r → ∃ g, At g c (pick (rd T9 (q (rd B.v (j + i) % 1024) * 729 + q (rd B.v (j + i) / 1024 % 1024))) (q (729 + rd B.v (j + i) / 1048576) - 729)) ∧ S 19 g) →
    RowOK c R → RowOK c (marks B q r j R)
  | 0, _, _, _, h => h
  | r + 1, j, R, a, h => by
    unfold marks
    refine marks_ok r (j + 1) _ (fun i hi => ?_) fun x hx => ?_
    · have := a (i + 1) (by omega)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    · rcases bit_setBit hx with e | e
      · rw [e]; exact a 0 (Nat.succ_pos _)
      · exact h x e
theorem cellMarks_ok {B c v q R} (hB : BackOK B) (hc : c < 44089920) (hv : Below 2 v) (hq : IsPl q (invW v))
    (hS : ∀ w, BackW w → S 19 (w ++ invW v)) (h : RowOK c R) : RowOK c (cellMarks B q (cWord c v) R) := by
  unfold cellMarks
  refine marks_ok _ _ _ (fun i hi => ?_) h
  obtain ⟨w, w1, w2, w3⟩ := hB _ (cWord_lt hc hv) i hi
  exact mark_ok hc hv w1 w2 hq hS w3

theorem up_ok {α : Type} {f : Nat → α → α} {P : α → Prop} : ∀ {r i a}, (∀ j a, i ≤ j → j < i + r → P a → P (f j a)) → P a → P (up f r i a)
  | 0, _, _, _, h => h
  | r + 1, i, a, s, h => by
    unfold up
    exact up_ok (fun j a h1 h2 => s j a (by omega) (by omega)) (s i a (Nat.le_refl _) (by omega) h)

theorem back_S {w v n} (hw : BackW w) (hv : Below 2 v) (hn : v.length ≤ n) (a) : S (11 + n) (w ++ invW (pw a ++ v)) := by
  obtain ⟨b, u, u1, u2, rfl⟩ := hw.split
  refine ⟨b, 4 * a, u ++ invW v, u1.append (invW_below hv), by rw [List.length_append, invW_length]; omega, ?_⟩
  rw [invW_append, (pw_facts a).2.1]
  simp only [List.append_assoc]
  exact Same.refl _

theorem four_below {i} (h : i < 256) : Below 2 (four i) := by
  intro m hm; unfold four at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega
theorem fHead_below {h} : Below 2 (fHead h) := (pw_below _).append (four_below (Nat.mod_lt _ (by decide)))
theorem half_turn {P W C t} (hW : W < 2187) (ht : t < 8) (e : P * 2187 + W = C) :
    rd TP (P * 8 + t) * 2187 + rd TW (W * 8 + t) = cTurn C t ∧ rd TW (W * 8 + t) < 2187 := by
  refine ⟨?_, of_decide_eq_true (below_iff.1 tw_run (W * 8 + t) (by omega))⟩
  unfold cTurn; rw [← e, show (P * 2187 + W) / 2187 = P by omega, show (P * 2187 + W) % 2187 = W by omega]
theorem tails_step {T B h r f i P W R} {G : ByteArray → Prop}
    (s : ∀ k, k < 4 → ∀ R, G R → G (tails T B h r (1 - f) (i * 4 + k) (rd TP (P * 8 + (4 * f + k))) (rd TW (W * 8 + (4 * f + k))) R)) (a : G R) :
    G (tails T B h (r + 1) f i P W R) := by
  unfold tails
  exact s 3 (by decide) _ (s 2 (by decide) _ (s 1 (by decide) _ (s 0 (by decide) _ a)))

structure TabsOK (T : Tabs) : Prop where
  uh : ∀ h, h < 1280 → ∀ t, t < 738 → rd T.uh (h * 738 + t) = undo (fHead h) t
  ut : ∀ h, h < 256 → ∀ t, t < 738 → rd T.ut (h * 738 + t) = undo (four h) t
  u5 : ∀ h, h < 5 → ∀ t, t < 738 → rd T.u5 (h * 738 + t) = undo (pw h) t

theorem IsPl.lt {q w} (h : IsPl q w) (hw : Below 2 w) {t} (ht : t < 738) : q t < 738 := by
  by_cases c : t < 729
  · have := h.1 (t / 81) (t / 9 % 9) (t % 9) (by omega) (by omega) (by omega)
    rw [show t / 81 * 81 + t / 9 % 9 * 9 + t % 9 = t by omega] at this
    have a := pl_lt hw (p := t / 81) (by omega); have b := pl_lt hw (p := t / 9 % 9) (by omega); have d := pl_lt hw (p := t % 9) (by omega)
    omega
  · have := h.2 (t - 729) (by omega)
    rw [show 729 + (t - 729) = t by omega] at this
    have := pl_lt hw (p := t - 729) (by omega); omega

theorem row_ok {T B c} (hT : TabsOK T) (hB : BackOK B) (hc : c < 44089920) : RowOK c (row T B c) := by
  unfold row
  dsimp only
  refine up_ok (P := RowOK c) (fun h R _ hh a => ?_) (up_ok (P := RowOK c) (fun a R _ ha b => ?_) fun x hx => ?_)
  · have hh : h < 1280 := by omega
    have H := fHead_below (h := h)
    have N : (cWord c (fHead h) / 2187) * 2187 + cWord c (fHead h) % 2187 = cWord c (fHead h) := by omega
    refine tails_step (r := 3) (G := RowOK c) (fun k1 h1 R a => ?_) a
    have t1 := half_turn (t := 4 * 1 + k1) (Nat.mod_lt _ (by decide)) (by omega) N
    refine tails_step (r := 2) (G := RowOK c) (fun k2 h2 R a => ?_) a
    have t2 := half_turn (t := 4 * (1 - 1) + k2) t1.2 (by omega) t1.1
    refine tails_step (r := 1) (G := RowOK c) (fun k3 h3 R a => ?_) a
    have t3 := half_turn (t := 4 * (1 - (1 - 1)) + k3) t2.2 (by omega) t2.1
    refine tails_step (r := 0) (G := RowOK c) (fun k4 h4 R a => ?_) a
    have t4 := half_turn (t := 4 * (1 - (1 - (1 - 1))) + k4) t3.2 (by omega) t3.1
    unfold tails
    dsimp only
    split
    case isFalse => exact a
    rw [t4.1]
    generalize hi : (((0 * 4 + k1) * 4 + k2) * 4 + k3) * 4 + k4 = i
    have i6 : i < 256 := by omega
    have F := four_below i6
    have e : cTurn (cTurn (cTurn (cTurn (cWord c (fHead h)) (4 * 1 + k1)) (4 * (1 - 1) + k2)) (4 * (1 - (1 - 1)) + k3)) (4 * (1 - (1 - (1 - 1))) + k4) =
        cWord c (fHead h ++ four i) := by
      rw [cWord_app]
      unfold four
      rw [show i / 64 % 4 = k1 by omega, show i / 16 % 4 = k2 by omega, show i / 4 % 4 = k3 by omega, show i % 4 = k4 by omega,
        show 4 * (1 - 1) + k2 = k2 by omega, show 4 * (1 - (1 - (1 - 1))) + k4 = k4 by omega, show 4 * 1 + k1 = 4 + k1 by omega,
        show 4 * (1 - (1 - 1)) + k3 = 4 + k3 by omega, cWord_cons, cWord_cons, cWord_cons, cWord_cons, cWord_nil]
    rw [e]
    refine cellMarks_ok hB hc (H.append F) ?_ (fun w hw => ?_) a
    · rw [invW_append]
      have p := undo_pl (four i)
      refine ((p.comp (invW_below F) (invW_below H) (undo_pl (fHead h)))).congr fun t ht => ?_
      dsimp only
      rw [hT.ut i i6 t ht, hT.uh h hh _ (p.lt (invW_below F) ht)]
    · unfold fHead
      rw [List.append_assoc]
      have : (four (h % 256) ++ four i).length ≤ 8 := by rw [List.length_append]; exact Nat.le_refl 8
      exact back_S hw ((four_below (Nat.mod_lt _ (by decide))).append F) this _
  · refine cellMarks_ok hB hc (pw_below a) ((undo_pl (pw a)).congr fun t ht => hT.u5 a (by omega) t ht) (fun w hw => ?_) b
    have := back_S hw Below.nil (Nat.le_refl 0) a
    rw [List.append_nil] at this
    exact this.mono (by decide)
  · rw [bit_zero] at hx; exact absurd hx (by decide)
end Megaminx.Two
