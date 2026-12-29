import Megaminx.Plain
import Megaminx.Perm
/-! # The step from 3 to 2 faces, with edge flips -/
namespace Megaminx

/-- Flip of the edge at place `l` that belongs to edge `x`. -/
def flipBit (g : List Nat) (x : Nat) : Nat := (rd refs (follow EM g (2 * x)) + rd refs (2 * x)) % 2

theorem refs_ok : (below 60 fun l => decide (rd refs l < 2) && rd refs (nxt 2 l) == 1 - rd refs l) = true := by native_decide
theorem refs_turn : (below 48 fun m => sum 30 (fun s => rd refs (rd EM (60 * m + 2 * s)) + rd refs (2 * s)) % 2 == 0) = true := by native_decide
theorem small_counts : nEdge 3 = 12 ∧ nEdge 2 = 9 ∧ nCorner 3 = 10 ∧ nCorner 2 = 8 ∧ nEdge 12 = 30 ∧ nCorner 12 = 20 := by native_decide

theorem ref_lt {l} (h : l < 60) : rd refs l < 2 := by
  have := below_iff.1 refs_ok l h; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
theorem ref_nxt {l} (h : l < 60) : rd refs (nxt 2 l) = 1 - rd refs l := by
  have := below_iff.1 refs_ok l h; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2

theorem slot_perm {g} (h : Below 12 g) : IsPerm 30 fun x => follow EM g (2 * x) / 2 :=
  ⟨fun x hx => by have := goodE.follow_lt h (l := 2 * x) (by omega); omega, fun x y hx hy e => same_edge h (by omega) (by omega) e⟩

/-- The change of flips by a turn only depends on the place. -/
theorem change_slot {m l} (hm : m < 48) (hl : l < 60) :
    (rd refs (rd EM (60 * m + l)) + rd refs l) % 2 = (rd refs (rd EM (60 * m + 2 * (l / 2))) + rd refs (2 * (l / 2))) % 2 := by
  by_cases c : l = 2 * (l / 2)
  · rw [← c]
  · have e : l = nxt 2 (2 * (l / 2)) := by unfold nxt; omega
    have hs : 2 * (l / 2) < 60 := by omega
    have a := goodE.lt m _ hm hs
    have := ref_lt a; have := ref_lt hs
    have n1 := ref_nxt a; have n2 := ref_nxt hs
    rw [← goodE.nxt m _ hm hs, ← e] at n1
    rw [← e] at n2
    omega

theorem sum_mod {f g : Nat → Nat} : ∀ {n}, (∀ x, x < n → f x % 2 = g x % 2) → sum n f % 2 = sum n g % 2
  | 0, _ => rfl
  | n + 1, h => by
    have a := sum_mod (fun x hx => h x (Nat.lt_succ_of_lt hx)); have b := h n (Nat.lt_succ_self _)
    show (sum n f + f n) % 2 = (sum n g + g n) % 2; omega
theorem sum_add (f g : Nat → Nat) : ∀ n, sum n (fun x => f x + g x) = sum n f + sum n g
  | 0 => rfl
  | n + 1 => by simp only [sum]; rw [sum_add f g n]; omega

/-- The number of flipped edges is even. -/
theorem flips_even {g} (h : Below 12 g) : sum 30 (flipBit g) % 2 = 0 := by
  have key : ∀ (g u : List Nat), Below 12 g → Below 12 u → sum 30 (fun x => rd refs (follow EM g (2 * x)) + rd refs (follow EM (g ++ u) (2 * x))) % 2 = 0 := by
    intro g u
    induction u generalizing g with
    | nil => 
      intro _ _
      rw [sum_mod (g := fun _ => 0) (fun x _ => by rw [List.append_nil]; show _ = 0; omega)]; decide
    | cons m u ih =>
      intro hg hu
      have a := ih (g ++ [m]) (hg.append fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head) hu.tail
      rw [show g ++ [m] ++ u = g ++ m :: u by simp] at a
      have b : sum 30 (fun x => rd refs (rd EM (60 * m + follow EM g (2 * x))) + rd refs (follow EM g (2 * x))) % 2 = 0 := by
        rw [sum_mod (g := fun x => (fun s => rd refs (rd EM (60 * m + 2 * s)) + rd refs (2 * s)) (follow EM g (2 * x) / 2))
          (fun x hx => change_slot hu.head (goodE.follow_lt hg (by omega))), sum_perm (fun s => rd refs (rd EM (60 * m + 2 * s)) + rd refs (2 * s)) (slot_perm hg)]
        have := below_iff.1 refs_turn m hu.head
        exact (beq_iff_eq _ _).1 this
      rw [sum_add] at a b ⊢
      simp only [follow_one] at a
      omega
  have := key [] g Below.nil h
  rw [← this]
  apply sum_mod
  intro x _
  show (rd refs (follow EM g (2 * x)) + rd refs (2 * x)) % 2 % 2 = (rd refs (2 * x) + rd refs (follow EM g (2 * x))) % 2
  omega

/-- Flips of the 12 places as bits. -/
def F (g : List Nat) : Nat := flips (follow EM g) 12 0

theorem flips_lt {f} : ∀ {k fl}, (∀ x, x < k → f (2 * x) / 2 < 12) → flips f k fl < 2 ^ 12
  | 0, _, _ => by show 0 < _; decide
  | k + 1, fl, h => by
    unfold flips
    apply Nat.xor_lt_two_pow (flips_lt fun x hx => h x (Nat.lt_succ_of_lt hx))
    have := h k (Nat.lt_succ_self _)
    have : f (2 * k) / 2 + 1 ≤ 12 := this
    rw [Nat.shiftLeft_eq]
    calc _ < 2 * 2 ^ (f (2 * k) / 2) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (Nat.pos_pow_of_pos _ (by decide))
      _ = 2 ^ (f (2 * k) / 2 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) this

theorem testBit_small {b s i} (hb : b < 2) : (b <<< s).testBit i = (decide (s = i) && b == 1) := by
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_testBit, Bool.and_comm]; rfl
  · rw [testBit_one_shift, Bool.and_comm]; rfl

/-- Bit of the place that edge place `x` goes to. -/
theorem flips_bit {f fl} : ∀ {k}, (∀ x y, x < k → y < k → f (2 * x) / 2 = f (2 * y) / 2 → x = y) →
    (∀ x, x < k → (flips f k fl).testBit (f (2 * x) / 2) = (((fl >>> x) + rd refs (f (2 * x)) + rd refs (2 * x)) % 2 == 1)) ∧
    (∀ s, (∀ x, x < k → f (2 * x) / 2 ≠ s) → (flips f k fl).testBit s = false)
  | 0, _ => ⟨fun x h => absurd h (Nat.not_lt_zero _), fun s _ => Nat.zero_testBit _⟩
  | k + 1, i => by
    obtain ⟨a, b⟩ := flips_bit (f := f) (fl := fl) (k := k) (fun x y hx hy => i x y (Nat.lt_succ_of_lt hx) (Nat.lt_succ_of_lt hy))
    constructor
    · intro x hx
      unfold flips
      rw [Nat.testBit_xor, testBit_small (Nat.mod_lt _ (by decide))]
      by_cases c : x = k
      · subst c
        rw [b _ (fun y hy e => by have := i y x (by omega) hx e; omega), decide_eq_true rfl, Bool.true_and]; exact Bool.false_xor _
      · rw [a x (by omega), decide_eq_false (fun e => c (i k x (by omega) hx e).symm), Bool.false_and]; exact Bool.xor_false _
    · intro s hs
      unfold flips
      rw [Nat.testBit_xor, testBit_small (Nat.mod_lt _ (by decide)), b s (fun x hx => hs x (Nat.lt_succ_of_lt hx)),
        decide_eq_false (hs k (Nat.lt_succ_self _))]; rfl

theorem shift_mod (fl x : Nat) : (fl >>> x) % 2 = if fl.testBit x then 1 else 0 := by
  rw [Nat.testBit_to_div_mod, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_lt (fl / 2 ^ x) (show 2 > 0 by decide)
  split
  · next h => exact of_decide_eq_true h
  · next h => exact (Nat.mod_two_eq_zero_or_one _).resolve_right fun c => h (decide_eq_true c)

section
variable {g : List Nat} (h : State 3 g)
theorem State.slot12 : IsPerm 12 fun x => follow EM g (2 * x) / 2 := by
  have c := small_counts
  refine ⟨fun x hx => ?_, fun x y hx hy e => same_edge h.legal (by omega) (by omega) e⟩
  have := goodE.fixed_lt h.legal h.edge (l := 2 * x) (by omega) (by omega)
  show follow EM g (2 * x) / 2 < 12
  omega
theorem State.F_bit {x} (hx : x < 12) : (F g).testBit (follow EM g (2 * x) / 2) = (flipBit g x == 1) := by
  unfold F
  rw [(flips_bit h.slot12.inj).1 x hx]; unfold flipBit
  rw [show 0 >>> x = 0 by rw [Nat.shiftRight_eq_div_pow, Nat.zero_div], Nat.zero_add]
theorem State.F_lt : F g < 2 ^ 12 := flips_lt h.slot12.lt

theorem State.even12 : sum 12 (flipBit g) % 2 = 0 := by
  have a := flips_even h.legal
  have c := small_counts
  have z : ∀ n, n ≤ 18 → sum (12 + n) (flipBit g) = sum 12 (flipBit g) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      show sum (12 + n) (flipBit g) + flipBit g (12 + n) = _
      rw [ih (by omega)]
      have : follow EM g (2 * (12 + n)) = 2 * (12 + n) := h.edge _ (by omega) (by omega)
      unfold flipBit; rw [this]; omega
  rw [← z 18 (Nat.le_refl _)]; exact a

theorem parity_sum (fl) : ∀ k, parity k fl = sum k (fun x => (fl >>> x) % 2) % 2
  | 0 => rfl
  | k + 1 => by
    simp only [sum, parity]
    rw [parity_sum fl k]; omega
/-- The last flip follows from the others. -/
theorem State.F_parity : F g % 2048 + 2048 * parity 11 (F g % 2048) = F g := by
  have lt := h.F_lt
  have s : sum 12 (fun s => (F g >>> s) % 2) % 2 = 0 := by
    rw [← sum_perm (fun s => (F g >>> s) % 2) h.slot12, ← h.even12]
    congr 1
    apply sum_congr
    intro x hx
    rw [shift_mod, h.F_bit hx]
    have : flipBit g x < 2 := Nat.mod_lt _ (by decide)
    have : flipBit g x = 0 ∨ flipBit g x = 1 := by omega
    rcases this with e | e <;> rw [e] <;> rfl
  have p : parity 11 (F g % 2048) = sum 11 (fun s => (F g >>> s) % 2) % 2 := by
    rw [parity_sum]; congr 1
    apply sum_congr; intro x hx
    rw [shift_mod, shift_mod, show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hx, Bool.true_and]
  have t : sum 12 (fun s => (F g >>> s) % 2) = sum 11 (fun s => (F g >>> s) % 2) + (F g >>> 11) % 2 := rfl
  have u : F g >>> 11 = F g / 2048 := by rw [Nat.shiftRight_eq_div_pow]
  rw [p]; rw [t, u] at s; omega
end

/-- The row of a position. -/
def flipSt (g : List Nat) : Nat := idx 12 3 (fun j => follow EM g (2 * (9 + j)) / 2) * 2048 + F g % 2048

theorem push_loop (h : Nat → Nat) (P : Array Nat) : ∀ n, (loop (fun i A => A.push (h i)) n P).size = P.size + n ∧
    (∀ j, j < P.size → rd (loop (fun i A => A.push (h i)) n P) j = rd P j) ∧ ∀ j, j < n → rd (loop (fun i A => A.push (h i)) n P) (P.size + j) = h j
  | 0 => ⟨rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨a, b, c⟩ := push_loop h P n
    unfold loop
    refine ⟨by rw [Array.size_push, a]; rfl, fun j hj => ?_, fun j hj => ?_⟩
    · rw [rd_push, if_neg (by omega)]; exact b j hj
    · rw [rd_push, a]
      by_cases e : j = n
      · rw [if_pos (by omega), e]
      · rw [if_neg (by omega)]; exact c j (by omega)

/-- The flips with the last one filled in. -/
def ext (fl : Nat) : Nat := fl + 2048 * parity 11 fl
theorem ext_split : (below 64 fun a => below 32 fun b => ext (64 * b + a) == ext a ^^^ ext (64 * b)) = true := by native_decide
theorem mod2_xor (x y r : Nat) : ((x + r) % 2 == 1) = xor (x % 2 == 1) (r % 2 == 1) ∧ (((x ^^^ y) % 2 == 1) = xor (x % 2 == 1) (y % 2 == 1)) := by
  constructor
  · have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases ‹x % 2 = 0 ∨ _› with a | a <;> rcases ‹r % 2 = 0 ∨ _› with b | b <;> rw [Nat.add_mod, a, b] <;> rfl
  · have t : ∀ z : Nat, (z % 2 == 1) = z.testBit 0 := fun z => by
      rw [Nat.testBit_zero]; have : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases this with e | e <;> rw [e] <;> rfl
    rw [t, t, t, Nat.testBit_xor]
theorem flips_xor (f : Nat → Nat) (x y) : ∀ k, flips f k (x ^^^ y) = flips f k x ^^^ (flips f k 0 ^^^ flips f k y)
  | 0 => by show 0 = 0 ^^^ (0 ^^^ 0); decide
  | k + 1 => by
    unfold flips
    rw [flips_xor f x y k]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, testBit_small (Nat.mod_lt _ (show 2 > 0 by decide))]
    have s : (x ^^^ y) >>> k = (x >>> k) ^^^ (y >>> k) := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    have z : (0 : Nat) >>> k = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.zero_div]
    rw [s, z]
    generalize hr : rd refs (f (2 * k)) + rd refs (2 * k) = r
    simp only [Nat.add_assoc, hr, (mod2_xor _ 0 r).1, (mod2_xor (x >>> k) (y >>> k) 0).2]
    cases decide (f (2 * k) / 2 = i) <;> cases (flips f k x).testBit i <;> cases (flips f k y).testBit i <;> cases (flips f k 0).testBit i <;>
      cases (x >>> k % 2 == 1) <;> cases (y >>> k % 2 == 1) <;> cases (r % 2 == 1) <;> rfl

theorem flipRow_mod (f r) : flipRow f r % 2048 = flips f 12 (ext (r % 2048)) % 2048 := by
  unfold flipRow ext; dsimp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
theorem xor_mod (a b : Nat) : (a ^^^ b) % 2048 = (a % 2048) ^^^ (b % 2048) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show 2048 = 2 ^ 11 from rfl]
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  cases decide (i < 11) <;> rfl

theorem flipAct_core {f} {r : Nat} {A : Array Nat} (e0 : ∀ p, p < 12 → rd A p = f (2 * p) / 2)
    (e1 : ∀ i, i < 64 → rd A (12 + i) = flipRow f i % 2048)
    (e2 : ∀ i, i < 32 → rd A (76 + i) = (flipRow f 0 % 2048) ^^^ (flipRow f (64 * i) % 2048)) : flipAct A r = flipRow f r := by
  have lt : r % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have w := flipRow_mod f
  have m1 : ∀ x, x < 2048 → flipRow f x % 2048 = flips f 12 (ext x) % 2048 := fun x hx => by rw [w, Nat.mod_eq_of_lt hx]
  have s := below_iff.1 (below_iff.1 ext_split (r % 2048 % 64) (Nat.mod_lt _ (by decide))) (r % 2048 / 64) (by omega)
  rw [beq_iff_eq, Nat.div_add_mod] at s
  have e : flipRow f r = moveE (fun p => f (2 * p) / 2) 12 3 (r / 2048) * 2048 + flips f 12 (ext (r % 2048)) % 2048 := rfl
  have e' : flipAct A r = moveE (rd A) 12 3 (r / 2048) * 2048 + (rd A (12 + r % 2048 % 64) ^^^ rd A (76 + r % 2048 / 64)) := rfl
  rw [e, e', moveE_congr (by decide) e0, e1 _ (Nat.mod_lt _ (by decide)), e2 _ (by omega), m1 _ (by omega), m1 0 (by omega), m1 (64 * _) (by omega),
    s, flips_xor f (ext (r % 2048 % 64)), xor_mod, xor_mod]; rfl
theorem flipPrep_ok (f : Nat → Nat) : (∀ p, p < 12 → rd (flipPrep f) p = f (2 * p) / 2) ∧ (∀ i, i < 64 → rd (flipPrep f) (12 + i) = flipRow f i % 2048) ∧
    (∀ i, i < 32 → rd (flipPrep f) (76 + i) = (flipRow f 0 % 2048) ^^^ (flipRow f (64 * i) % 2048)) := by
  have hP : ∀ p, p < 12 → rd (Array.ofFn (n := 12) fun p => f (2 * p.val) / 2) p = f (2 * p) / 2 := fun p hp => rd_ofFn hp
  have sP : (Array.ofFn (n := 12) fun p => f (2 * p.val) / 2).size = 12 := Array.size_ofFn _
  unfold flipPrep
  dsimp only
  generalize (Array.ofFn (n := 12) fun p => f (2 * p.val) / 2) = P at *
  have a := push_loop (fun i => flipRow f i % 2048) P 64
  generalize loop (fun i A => A.push (flipRow f i % 2048)) 64 P = Q at *
  have b := push_loop (fun i => (flipRow f 0 % 2048) ^^^ (flipRow f (64 * i) % 2048)) Q 32
  generalize loop (fun i A => A.push ((flipRow f 0 % 2048) ^^^ (flipRow f (64 * i) % 2048))) 32 Q = R at *
  rw [sP] at a
  rw [a.1] at b
  exact ⟨fun p hp => by rw [b.2.1 _ (by omega), a.2.1 _ hp, hP _ hp], fun i hi => by rw [b.2.1 _ (by omega)]; exact a.2.2 i hi, b.2.2⟩
theorem flipAct_ok {f} {r : Nat} : flipAct (flipPrep f) r = flipRow f r := let ⟨a, b, c⟩ := flipPrep_ok f; flipAct_core a b c

/-- Where a place goes. -/
theorem F_place {f : Nat → Nat} {g h : List Nat} (hg : State 3 g) (hh : State 3 h) (e : ∀ l, l < 60 → f (follow EM g l) = follow EM h l) : ∀ x, x < 12 →
    f (2 * (follow EM g (2 * x) / 2)) / 2 = follow EM h (2 * x) / 2 ∧
      (rd refs (f (2 * (follow EM g (2 * x) / 2))) + rd refs (2 * (follow EM g (2 * x) / 2))) % 2 = (rd refs (follow EM h (2 * x)) + rd refs (follow EM g (2 * x))) % 2 := by
  intro x hx
  have gl := goodE.follow_lt hg.legal (l := 2 * x) (by omega)
  have hl := goodE.follow_lt hh.legal (l := 2 * x) (by omega)
  by_cases c : follow EM g (2 * x) = 2 * (follow EM g (2 * x) / 2)
  · rw [← c, e _ (by omega)]; exact ⟨rfl, rfl⟩
  · have n : 2 * (follow EM g (2 * x) / 2) = nxt 2 (follow EM g (2 * x)) := by unfold nxt; omega
    have n2 : nxt 2 (2 * x) < 60 := by unfold nxt; omega
    rw [n, ← goodE.follow_nxt hg.legal (by omega), e _ n2, goodE.follow_nxt hh.legal (by omega), goodE.follow_nxt hg.legal (by omega), ref_nxt gl, ref_nxt hl]
    have := ref_lt gl; have := ref_lt hl
    constructor
    · unfold nxt; omega
    · omega
theorem F_step {f g h} (hg : State 3 g) (hh : State 3 h) (e : ∀ l, l < 60 → f (follow EM g l) = follow EM h l) : flips f 12 (F g) = F h := by
  have pg := hg.slot12; have ph := hh.slot12
  have to := F_place hg hh e
  have inj : ∀ x y, x < 12 → y < 12 → f (2 * x) / 2 = f (2 * y) / 2 → x = y := by
    intro x y hx hy q
    obtain ⟨x', x1, rfl⟩ := pg.surj hx
    obtain ⟨y', y1, rfl⟩ := pg.surj hy
    have q := (to x' x1).1.symm.trans (q.trans (to y' y1).1)
    rw [ph.inj x' y' x1 y1 q]
  apply Nat.eq_of_testBit_eq
  intro s
  by_cases hs : s < 12
  · obtain ⟨x, x1, rfl⟩ := ph.surj hs
    rw [hh.F_bit x1, ← (to x x1).1, (flips_bit inj).1 _ (pg.lt x x1)]
    have b := shift_mod (F g) (follow EM g (2 * x) / 2)
    rw [hg.F_bit x1] at b
    have c := (to x x1).2
    congr 1
    unfold flipBit at *
    have : (rd refs (follow EM g (2 * x)) + rd refs (2 * x)) % 2 = 0 ∨ (rd refs (follow EM g (2 * x)) + rd refs (2 * x)) % 2 = 1 := by omega
    rcases this with q | q
    · rw [q, if_neg (by decide)] at b; omega
    · rw [q, if_pos (by decide)] at b; omega
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hh.F_lt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (flips_lt fun x hx => by
        obtain ⟨x', x1, rfl⟩ := pg.surj hx
        rw [(to x' x1).1]; exact ph.lt x' x1) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem stage3 : StageOK (mkStage 3 2) := by
  have c := small_counts
  exact ⟨rfl, by decide, by decide, by show 1 ≤ nEdge 2 ∧ nEdge 2 ≤ nEdge 3; omega, by show 1 ≤ nCorner 2 ∧ nCorner 2 ≤ nCorner 3; omega⟩

theorem row_div {a b : Nat} (h : b < 2048) : (a * 2048 + b) / 2048 = a ∧ (a * 2048 + b) % 2048 = b := by omega
theorem flip_model : Model flipSpace flipSt where
  a := by decide
  nC := by show 30 = 3 * nCorner 3; have := small_counts; omega
  two := by show 2 ≤ nCorner 3; have := small_counts; omega
  n1 := rfl
  lt g h := by
    have := idx_lt (n := 12) (k := 3) (t := fun j => follow EM g (2 * (9 + j)) / 2) (fun j hj => (State.slot12 h).lt (9 + j) (by omega))
    show _ * 2048 + _ < 1728 * 2048
    have : idx 12 3 (fun j => follow EM g (2 * (9 + j)) / 2) < 1728 := this
    omega
  ok g h := by
    show distinct 1 12 3 (flipSt g / 2048) [] = true
    unfold flipSt
    rw [(row_div (Nat.mod_lt _ (by decide))).1]
    apply distinct_idx (fun j hj => (State.slot12 h).lt (9 + j) (by omega))
    · intro i j hi hj e
      simp only [Nat.div_one] at e
      have := (State.slot12 h).inj (9 + i) (9 + j) (by omega) (by omega) e
      omega
    · intro j _; rfl
  row f g h hg hh e := by
    show flipRow f (flipSt g) = flipSt h
    have r : flipRow f (flipSt g) = moveE (fun p => f (2 * p) / 2) 12 3 (flipSt g / 2048) * 2048 + flips f 12 (ext (flipSt g % 2048)) % 2048 := rfl
    have q := row_div (a := idx 12 3 fun j => follow EM g (2 * (9 + j)) / 2) (Nat.mod_lt (F g) (show 2048 > 0 by decide))
    have p : ext (F g % 2048) = F g := State.F_parity hg
    rw [r]
    unfold flipSt
    rw [q.1, q.2, p, F_step hg hh e, moveE_idx (fun j hj => (State.slot12 hg).lt (9 + j) (by omega))]
    congr 2
    exact idx_congr fun j hj => (F_place hg hh e (9 + j) (by omega)).1
  act f r _ := flipAct_ok

/-- No edge is flipped, judged by the reference sides. -/
def Unflipped (g : List Nat) : Prop := ∀ x, x < 30 → rd refs (follow EM g (2 * x)) = rd refs (2 * x)

theorem flip_home {g} (h : State 3 g) (hh : Home flipSpace flipSt g) : State 2 g ∧ Unflipped g := by
  obtain ⟨h1, h2, h3⟩ := hh
  have c := small_counts
  have h1 : flipSt g = homeDigits 1 12 3 11 * 2048 := h1
  unfold flipSt at h1
  have q := row_div (a := idx 12 3 fun j => follow EM g (2 * (9 + j)) / 2) (Nat.mod_lt (F g) (show 2048 > 0 by decide))
  have q' := row_div (a := homeDigits 1 12 3 11) (b := 0) (by decide)
  rw [h1] at q
  have pos := q.1.symm.trans q'.1
  have fl : F g % 2048 = 0 := q.2.symm.trans q'.2
  have F0 : F g = 0 := by rw [← State.F_parity h, fl]; decide
  have same : ∀ x, x < 12 → rd refs (follow EM g (2 * x)) = rd refs (2 * x) := by
    intro x hx
    have b := State.F_bit h hx
    rw [F0, Nat.zero_testBit] at b
    have l1 := ref_lt (goodE.follow_lt h.legal (l := 2 * x) (by omega)); have l2 := ref_lt (l := 2 * x) (by omega)
    have b : flipBit g x ≠ 1 := fun e => by rw [e] at b; exact absurd b (by decide)
    unfold flipBit at b; omega
  have unfl : Unflipped g := fun x hx => by
    by_cases l : x < 12
    · exact same x l
    · rw [h.edge (2 * x) (by omega) (by omega)]
  rw [home_idx _ _ (by decide)] at pos
  have dig := idx_inj (fun j hj => (State.slot12 h).lt (9 + j) (by omega)) (fun j hj => by omega) pos
  have kE : (mkStage 3 2).kE = 3 := by show nEdge 3 - nEdge 2 = 3; omega
  have kC : (mkStage 3 2).kC = 2 := by show nCorner 3 - nCorner 2 = 2; omega
  refine ⟨⟨h.legal, stage3.edge_home h fun j hj => ?_, stage3.corner_home h fun j hj => ?_⟩, unfl⟩
  · rw [kE] at hj
    show follow EM g (2 * (nEdge 2 + j)) = 2 * (nEdge 2 + j)
    rw [c.2.1]
    have d := dig j hj
    have s := same (9 + j) (by omega)
    by_cases e : follow EM g (2 * (9 + j)) = 2 * (9 + j)
    · exact e
    · have : follow EM g (2 * (9 + j)) = nxt 2 (2 * (9 + j)) := by unfold nxt; omega
      rw [this, ref_nxt (by omega)] at s
      have := ref_lt (l := 2 * (9 + j)) (by omega); omega
  · rw [kC] at hj
    show follow CM g (3 * (nCorner 2 + j)) = 3 * (nCorner 2 + j)
    have h2 : follow CM g (3 * nCorner 3 - 3) = 3 * nCorner 3 - 3 := h2
    have h3 : follow CM g (3 * nCorner 3 - 6) = 3 * nCorner 3 - 6 := h3 rfl
    rw [c.2.2.1] at h2 h3
    rw [c.2.2.2.1]
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact h3
    · exact h2
end Megaminx
