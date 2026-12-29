import Megaminx.Run
/-! # Turns make even rearrangements, and corners keep their total twist -/
namespace Megaminx

/-- Number of pairs in the wrong order. -/
def inv (n : Nat) (p : Nat → Nat) : Nat := sum n fun i => sum i fun j => if p i < p j then 1 else 0
/-- Exchange the values `s` and `s + 1`. -/
def sw (s v : Nat) : Nat := if v = s then s + 1 else if v = s + 1 then s else v

theorem inv_congr {n p q} (h : ∀ x, x < n → p x = q x) : inv n p = inv n q :=
  sum_congr fun i hi => sum_congr fun j hj => by rw [h i hi, h j (Nat.lt_trans hj hi)]

theorem sw_lt {s n v} (hs : s + 1 < n) (h : v < n) : sw s v < n := by unfold sw; split <;> (try split) <;> omega
theorem sw_inj {s v w} (h : sw s v = sw s w) : v = w := by unfold sw at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
theorem IsPerm.sw {n p s} (h : IsPerm n p) (hs : s + 1 < n) : IsPerm n fun x => sw s (p x) :=
  ⟨fun x hx => sw_lt hs (h.lt x hx), fun x y hx hy e => h.inj x y hx hy (sw_inj e)⟩

theorem inv_sw {n p s} (h : IsPerm n p) (hs : s + 1 < n) : (inv n (fun x => sw s (p x)) + inv n p) % 2 = 1 := by
  obtain ⟨a, a1, a2⟩ := h.surj (show s < n by omega)
  obtain ⟨b, b1, b2⟩ := h.surj hs
  have ab : a ≠ b := fun e => by subst e; omega
  -- the two places, in order
  obtain ⟨lo, hi, l1, l2, l3⟩ : ∃ lo hi, lo < hi ∧ hi < n ∧ ((p lo = s ∧ p hi = s + 1) ∨ (p lo = s + 1 ∧ p hi = s)) := by
    by_cases c : a < b
    · exact ⟨a, b, c, b1, .inl ⟨a2, b2⟩⟩
    · exact ⟨b, a, by omega, a1, .inr ⟨b2, a2⟩⟩
  have term : ∀ i j, i < n → j < i → ¬ (i = hi ∧ j = lo) → (if sw s (p i) < sw s (p j) then 1 else 0) = (if p i < p j then 1 else 0) := by
    intro i j hi' hj c
    have ne : p i ≠ p j := fun e => by have := h.inj i j hi' (by omega) e; omega
    have q1 : p i = p hi → i = hi := h.inj i hi hi' l2
    have q2 : p i = p lo → i = lo := h.inj i lo hi' (by omega)
    have q3 : p j = p hi → j = hi := h.inj j hi (by omega) l2
    have q4 : p j = p lo → j = lo := h.inj j lo (by omega) (by omega)
    have nn : ¬ (p i = s ∧ p j = s + 1) ∧ ¬ (p i = s + 1 ∧ p j = s) := by
      constructor
      all_goals
        rintro ⟨x, y⟩
        rcases l3 with ⟨u, v⟩ | ⟨u, v⟩
        · first
          | (have := q1 (by omega); have := q4 (by omega); omega)
          | (have := q2 (by omega); have := q3 (by omega); omega)
        · first
          | (have := q1 (by omega); have := q4 (by omega); omega)
          | (have := q2 (by omega); have := q3 (by omega); omega)
    congr 1
    unfold sw
    apply propext
    split <;> split <;> (try split) <;> (try split) <;> omega
  have row := sum_change (f := fun j => if sw s (p hi) < sw s (p j) then 1 else 0) (g := fun j => if p hi < p j then 1 else 0) (x0 := lo) (n := hi) l1
    (fun j hj c => term hi j l2 hj (by omega))
  have all := sum_change (f := fun i => sum i fun j => if sw s (p i) < sw s (p j) then 1 else 0) (g := fun i => sum i fun j => if p i < p j then 1 else 0)
    (x0 := hi) (n := n) l2 (fun i hi' c => sum_congr fun j hj => term i j hi' hj (by omega))
  have one : (if sw s (p hi) < sw s (p lo) then 1 else 0) + (if p hi < p lo then 1 else 0) = 1 := by
    have e1 : sw s s = s + 1 := if_pos rfl
    have e2 : sw s (s + 1) = s := by unfold sw; rw [if_neg (by omega), if_pos rfl]
    rcases l3 with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v, e1, e2]
    · rw [if_pos (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
  dsimp only at row all
  have i1 : inv n (fun x => sw s (p x)) = sum n fun i => sum i fun j => if sw s (p i) < sw s (p j) then 1 else 0 := rfl
  have i2 : inv n p = sum n fun i => sum i fun j => if p i < p j then 1 else 0 := rfl
  rw [i1, i2]
  omega

def sws (L : List Nat) (v : Nat) : Nat := L.foldl (fun v s => sw s v) v
theorem inv_sws {n} : ∀ {L : List Nat} {p}, (∀ s ∈ L, s + 1 < n) → IsPerm n p → (inv n (fun x => sws L (p x)) + inv n p + L.length) % 2 = 0
  | [], p, _, _ => by show (inv n p + inv n p + 0) % 2 = 0; omega
  | s :: L, p, h, hp => by
    have hs := h s (List.mem_cons_self _ _)
    have a := inv_sws (L := L) (fun t ht => h t (List.mem_cons_of_mem _ ht)) (hp.sw hs)
    have b := inv_sw hp hs
    show (inv n (fun x => sws L (sw s (p x))) + inv n p + (L.length + 1)) % 2 = 0
    omega

/-- Exchanges of neighbouring values that add up to `h`. -/
def swapsOf (n : Nat) (h : Nat → Nat) : List Nat :=
  let q := loop (fun v (A : Array Nat) => A.setD (h v) v) n (mkArray n 0)
  (loop (fun _ X => loop (fun s (X : Array Nat × List Nat) =>
    let a := rd X.1 s; let b := rd X.1 (s + 1)
    if a > b then ((X.1.setD s b).setD (s + 1) a, s :: X.2) else X) (n - 1) X) n (q, [])).2
def evenOK (M : Array Nat) (q n : Nat) : Bool :=
  below 48 fun m =>
    let L := swapsOf n fun v => rd M (60 * m + q * v) / q
    L.all (fun s => decide (s + 1 < n)) && L.length % 2 == 0 && below 60 fun l => rd M (60 * m + l) / q == sws L (l / q)
theorem evenE : evenOK EM 2 30 = true := by native_decide
theorem evenC : evenOK CM 3 20 = true := by native_decide

theorem follow_snoc (M g m l) : follow M (g ++ [m]) l = rd M (60 * m + follow M g l) := by rw [follow_append]; rfl

theorem even_word {st M q n N} (G : Good st M q N) (hq : 0 < q) (h60 : q * n = 60) (ok : evenOK M q n = true)
    (P : ∀ g, Below 12 g → IsPerm n fun x => follow M g (q * x) / q) {g} (hg : Below 12 g) : inv n (fun x => follow M g (q * x) / q) % 2 = 0 := by
  have key : ∀ (u g : List Nat), Below 12 g → Below 12 u → (inv n (fun x => follow M (g ++ u) (q * x) / q) + inv n (fun x => follow M g (q * x) / q)) % 2 = 0 := by
    intro u
    induction u with
    | nil => intro g _ _; rw [List.append_nil]; omega
    | cons m u ih =>
      intro g hg hu
      have a := ih (g ++ [m]) (hg.append fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head) hu.tail
      rw [show g ++ [m] ++ u = g ++ m :: u by simp] at a
      have t := below_iff.1 ok m hu.head
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, below_iff] at t
      have b := inv_sws t.1.1 (P g hg)
      have c : inv n (fun x => follow M (g ++ [m]) (q * x) / q) = inv n (fun x => sws (swapsOf n fun v => rd M (60 * m + q * v) / q) (follow M g (q * x) / q)) :=
        inv_congr fun x hx => by
          rw [follow_snoc]
          apply t.2
          exact G.follow_lt hg (by rw [← h60]; exact Nat.mul_lt_mul_of_pos_left hx hq)
      omega
  have := key g [] Below.nil hg
  have z : inv n (fun x => follow M [] (q * x) / q) = 0 := by
    have : ∀ k, sum k (fun i => sum i fun j => if follow M [] (q * i) / q < follow M [] (q * j) / q then 1 else 0) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show _ + sum k _ = 0
        rw [ih, Nat.zero_add]
        have : ∀ t, t ≤ k → sum t (fun j => if follow M [] (q * k) / q < follow M [] (q * j) / q then 1 else 0) = 0 := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ t ih' =>
            intro h
            show _ + (if follow M [] (q * k) / q < follow M [] (q * t) / q then 1 else 0) = 0
            rw [ih' (by omega), if_neg]
            show ¬ q * k / q < q * t / q
            rw [Nat.mul_div_cancel_left _ hq, Nat.mul_div_cancel_left _ hq]; omega
        exact this k (Nat.le_refl _)
    exact this n
  rw [List.nil_append, z] at this
  omega

theorem corner_perm {g} (h : Below 12 g) : IsPerm 20 fun x => follow CM g (3 * x) / 3 :=
  ⟨fun x hx => by have := goodC.follow_lt h (l := 3 * x) (by omega); omega, fun x y hx hy e => same_corner h (by omega) (by omega) e⟩
theorem even_edges {g} (h : Below 12 g) : inv 30 (fun x => follow EM g (2 * x) / 2) % 2 = 0 :=
  even_word goodE (by decide) (by decide) evenE (fun _ h => slot_perm h) h
theorem even_corners {g} (h : Below 12 g) : inv 20 (fun x => follow CM g (3 * x) / 3) % 2 = 0 :=
  even_word goodC (by decide) (by decide) evenC (fun _ h => corner_perm h) h

/-- Pieces that are home do not count. -/
theorem inv_restrict {n p} (h : ∀ x, x < n → p x < n) : ∀ k, (∀ x, n ≤ x → x < n + k → p x = x) → inv (n + k) p = inv n p
  | 0, _ => rfl
  | k + 1, e => by
    show inv (n + k) p + sum (n + k) (fun j => if p (n + k) < p j then 1 else 0) = _
    rw [inv_restrict h k (fun x a b => e x a (by omega))]
    have : ∀ t, t ≤ n + k → sum t (fun j => if p (n + k) < p j then 1 else 0) = 0 := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        show _ + (if p (n + k) < p t then 1 else 0) = 0
        rw [ih (by omega), if_neg]
        rw [e (n + k) (by omega) (by omega)]
        by_cases c : t < n
        · have := h t c; omega
        · rw [e t (by omega) (by omega)]; omega
    rw [this _ (Nat.le_refl _), Nat.add_zero]

theorem twist_turn : (below 48 fun m => (below 60 fun l => (rd CM (60 * m + l) + (3 - l % 3)) % 3 == rd CM (60 * m + 3 * (l / 3)) % 3) &&
    sum 20 (fun s => rd CM (60 * m + 3 * s)) % 3 == 0) = true := by native_decide
theorem sum_mod3 {f g : Nat → Nat} : ∀ {n}, (∀ x, x < n → f x % 3 = g x % 3) → sum n f % 3 = sum n g % 3
  | 0, _ => rfl
  | n + 1, h => by
    have a := sum_mod3 (fun x hx => h x (Nat.lt_succ_of_lt hx)); have b := h n (Nat.lt_succ_self _)
    show (sum n f + f n) % 3 = (sum n g + g n) % 3; omega
theorem twist_word {g} (hg : Below 12 g) : sum 20 (fun x => follow CM g (3 * x)) % 3 = 0 := by
  have key : ∀ (u g : List Nat), Below 12 g → Below 12 u → sum 20 (fun x => follow CM (g ++ u) (3 * x)) % 3 = sum 20 (fun x => follow CM g (3 * x)) % 3 := by
    intro u
    induction u with
    | nil => intro g _ _; rw [List.append_nil]
    | cons m u ih =>
      intro g hg hu
      have a := ih (g ++ [m]) (hg.append fun x hx => by rw [List.mem_singleton.1 hx]; exact hu.head) hu.tail
      rw [show g ++ [m] ++ u = g ++ m :: u by simp] at a
      rw [a]
      have t := below_iff.1 twist_turn m hu.head
      simp only [Bool.and_eq_true, beq_iff_eq, below_iff] at t
      have b := sum_perm (fun s => rd CM (60 * m + 3 * s)) (corner_perm hg)
      have c : sum 20 (fun x => follow CM (g ++ [m]) (3 * x)) % 3 = sum 20 (fun x => rd CM (60 * m + 3 * (follow CM g (3 * x) / 3)) + follow CM g (3 * x)) % 3 :=
        sum_mod3 fun x hx => by
          rw [follow_snoc]
          have := t.1 _ (goodC.follow_lt hg (l := 3 * x) (by omega))
          omega
      rw [c, sum_add]
      dsimp only at b
      omega
  have := key g [] Below.nil hg
  rw [List.nil_append] at this
  rw [this]
  native_decide
end Megaminx
