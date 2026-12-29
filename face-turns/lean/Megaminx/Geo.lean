import Megaminx.Bits
/-! # Facelets under turns -/
namespace Megaminx

theorem below_iff {n p} : below n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => exact ⟨fun _ i h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    rw [below, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self _), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def back (m : Nat) : Nat := m / 4 * 4 + (3 - m % 4)
/-- Neighbouring facelet of the same piece, for pieces with `q` facelets. -/
def nxt (q l : Nat) : Nat := l / q * q + (l % q + 1) % q
def mapOK (st M : Array Nat) (q : Nat) (N : Nat → Nat) : Bool :=
  below 48 (fun m => below 60 fun l =>
    let l' := rd M (60 * m + l)
    decide (l' < 60) && spin (turnOf m).1 (turnOf m).2 (rd st l) == rd st l' && rd M (60 * m + nxt q l) == nxt q l' &&
    rd M (60 * back m + l') == l) &&
  below 13 (fun b => below (4 * b) fun m => below 60 fun l => decide (l < q * N b) || rd M (60 * m + l) == l) &&
  below 13 (fun b => decide (q * N b ≤ 60))

theorem edgeOK : mapOK edgeSt EM 2 nEdge = true := by native_decide
theorem cornerOK : mapOK cornerSt CM 3 nCorner = true := by native_decide

/-- Everything the proofs need to know about a table of facelet maps. -/
structure Good (st M : Array Nat) (q : Nat) (N : Nat → Nat) : Prop where
  lt : ∀ m l, m < 48 → l < 60 → rd M (60 * m + l) < 60
  st : ∀ m l, m < 48 → l < 60 → spin (turnOf m).1 (turnOf m).2 (rd st l) = rd st (rd M (60 * m + l))
  nxt : ∀ m l, m < 48 → l < 60 → rd M (60 * m + nxt q l) = nxt q (rd M (60 * m + l))
  back : ∀ m l, m < 48 → l < 60 → rd M (60 * back m + rd M (60 * m + l)) = l
  fix : ∀ b m l, b < 13 → m < 4 * b → l < 60 → q * N b ≤ l → rd M (60 * m + l) = l
  le : ∀ b, b < 13 → q * N b ≤ 60

theorem good_of {st M q N} (h : mapOK st M q N = true) : Good st M q N := by
  simp only [mapOK, Bool.and_eq_true, below_iff, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h
  exact ⟨fun m l a b => (h.1.1 m a l b).1.1.1, fun m l a b => (h.1.1 m a l b).1.1.2, fun m l a b => (h.1.1 m a l b).1.2, fun m l a b => (h.1.1 m a l b).2,
    fun b m l hb a c d => (h.1.2 b hb m a l c).resolve_left (Nat.not_lt.2 d), h.2⟩
theorem goodE : Good edgeSt EM 2 nEdge := good_of edgeOK
theorem goodC : Good cornerSt CM 3 nCorner := good_of cornerOK

/-- Words that only turn the faces `0 .. a - 1`. -/
def Below (a : Nat) (w : List Nat) : Prop := ∀ m, m ∈ w → m < 4 * a
theorem Below.nil {a} : Below a [] := fun _ h => absurd h (List.not_mem_nil _)
theorem Below.append {a u v} (hu : Below a u) (hv : Below a v) : Below a (u ++ v) := fun m h => (List.mem_append.1 h).elim (hu m) (hv m)
theorem Below.head {a m w} (h : Below a (m :: w)) : m < 4 * a := h m (List.mem_cons_self _ _)
theorem Below.tail {a m w} (h : Below a (m :: w)) : Below a w := fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem Below.mono {a b w} (h : a ≤ b) (hw : Below a w) : Below b w := fun m hm => Nat.lt_of_lt_of_le (hw m hm) (Nat.mul_le_mul_left 4 h)

theorem follow_append (M u v l) : follow M (u ++ v) l = follow M v (follow M u l) := by
  induction u generalizing l with
  | nil => rfl
  | cons m u ih => exact ih _

section
variable {st M : Array Nat} {q : Nat} {N : Nat → Nat} (G : Good st M q N)
theorem Good.follow_lt {w l} (hw : Below 12 w) (h : l < 60) : follow M w l < 60 := by
  induction w generalizing l with
  | nil => exact h
  | cons m w ih => exact ih hw.tail (G.lt _ _ hw.head h)
theorem Good.follow_nxt {w l} (hw : Below 12 w) (h : l < 60) : follow M w (Megaminx.nxt q l) = Megaminx.nxt q (follow M w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons m w ih =>
    show follow M w (rd M _) = _
    rw [G.nxt m l hw.head h]; exact ih hw.tail (G.lt _ _ hw.head h)
theorem Good.follow_inj {w l l'} (hw : Below 12 w) (a : l < 60) (b : l' < 60) (h : follow M w l = follow M w l') : l = l' := by
  induction w generalizing l l' with
  | nil => exact h
  | cons m w ih =>
    have := ih hw.tail (G.lt m l hw.head a) (G.lt m l' hw.head b) h
    rw [← G.back m l hw.head a, this, G.back m l' hw.head b]
theorem Good.follow_fix {b w l} (hb : b < 13) (hw : Below b w) (h : l < 60) (k : q * N b ≤ l) : follow M w l = l := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    show follow M w (rd M _) = _
    rw [G.fix b m l hb hw.head h k]; exact ih hw.tail

/-- The position made by `g` has every piece home that the faces `0 .. a - 1` cannot move. -/
def Fixed (M : Array Nat) (q : Nat) (N : Nat → Nat) (a : Nat) (g : List Nat) : Prop := ∀ l, l < 60 → q * N a ≤ l → follow M g l = l
theorem Good.fixed_append {a g u} (ha : a < 13) (h : Fixed M q N a g) (hu : Below a u) : Fixed M q N a (g ++ u) := fun l hl k => by
  rw [follow_append, h l hl k]; exact G.follow_fix ha hu hl k
/-- Then the other pieces are among themselves. -/
theorem Good.fixed_lt {a g l} (hg : Below 12 g) (h : Fixed M q N a g) (hl : l < q * N a) (hl' : l < 60) : follow M g l < q * N a := by
  apply Nat.lt_of_not_le
  intro c
  have f := G.follow_lt hg hl'
  have := h _ f c
  have := G.follow_inj hg f hl' this
  omega
end

theorem invMap_spec {st M q N} (G : Good st M q N) {w} (hw : Below 12 w) {l} (hl : l < 60) : rd (invMap M w) (follow M w l) = l := by
  unfold invMap
  have key : ∀ n, n ≤ 60 → (loop (fun l A => A.setD (follow M w l) l) n (mkArray 60 0)).size = 60 ∧
      ∀ l, l < n → rd (loop (fun l A => A.setD (follow M w l) l) n (mkArray 60 0)) (follow M w l) = l := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨Array.size_mkArray 60 0, fun l h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro h
      obtain ⟨s, k⟩ := ih (by omega)
      unfold loop
      refine ⟨by rw [Array.size_setD]; exact s, fun l hl => ?_⟩
      have f : follow M w n < (loop (fun l A => A.setD (follow M w l) l) n (mkArray 60 0)).size := by rw [s]; exact G.follow_lt hw (by omega)
      have fl : follow M w l < 60 := G.follow_lt hw (by omega)
      have e : ∀ i, i < 60 → rd ((loop (fun l A => A.setD (follow M w l) l) n (mkArray 60 0)).setD (follow M w n) n) i =
          if follow M w n = i then n else rd (loop (fun l A => A.setD (follow M w l) l) n (mkArray 60 0)) i := by
        intro i hi
        generalize loop (fun l A => A.setD (follow M w l) l) n (mkArray 60 0) = A at *
        have hi' : i < A.size := by omega
        unfold rd Array.setD
        rw [dif_pos f]
        simp only [Array.getD, Array.size_set]
        rw [dif_pos hi', dif_pos hi']
        exact Array.get_set A ⟨_, f⟩ i hi' n
      rw [e _ fl]
      split
      · next c => exact G.follow_inj hw (by omega) (by omega) c
      · next c =>
        apply k l
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
        · exact h
        · exact absurd (by rw [h]) c
  exact (key 60 (Nat.le_refl _)).2 l hl
end Megaminx
