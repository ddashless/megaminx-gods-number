import Megaminx.Geo
/-! # Rows: the places of a few pieces as one number -/
namespace Megaminx

/-- The number with digits `t 0, ..., t (k - 1)`. -/
def idx (n : Nat) : (k : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, t => idx n k t * n + t k

theorem idx_lt {n t} : ∀ {k}, (∀ j, j < k → t j < n) → idx n k t < n ^ k
  | 0, _ => Nat.one_pos
  | k + 1, h => by
    have a := idx_lt (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have b := h k (Nat.lt_succ_self _)
    show idx n k t * n + t k < n ^ (k + 1)
    rw [Nat.pow_succ]
    calc idx n k t * n + t k < idx n k t * n + n := Nat.add_lt_add_left b _
      _ = (idx n k t + 1) * n := (Nat.succ_mul _ _).symm
      _ ≤ n ^ k * n := Nat.mul_le_mul_right _ a
theorem idx_div {n k t} (h : t k < n) : idx n (k + 1) t / n = idx n k t := by
  show (idx n k t * n + t k) / n = _
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
theorem idx_mod {n k t} (h : t k < n) : idx n (k + 1) t % n = t k := by
  show (idx n k t * n + t k) % n = _
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem idx_congr {n t t'} : ∀ {k}, (∀ j, j < k → t j = t' j) → idx n k t = idx n k t'
  | 0, _ => rfl
  | k + 1, h => by
    show idx n k t * n + t k = idx n k t' * n + t' k
    rw [idx_congr (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self _)]
theorem idx_inj {n t t'} : ∀ {k}, (∀ j, j < k → t j < n) → (∀ j, j < k → t' j < n) → idx n k t = idx n k t' → ∀ j, j < k → t j = t' j
  | 0, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, h', e, j, hj => by
    have a := h k (Nat.lt_succ_self _); have b := h' k (Nat.lt_succ_self _)
    have e1 := congrArg (· / n) e; have e2 := congrArg (· % n) e
    simp only [idx_div a, idx_div b, idx_mod a, idx_mod b] at e1 e2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · exact idx_inj (fun j hj => h j (Nat.lt_succ_of_lt hj)) (fun j hj => h' j (Nat.lt_succ_of_lt hj)) e1 j c
    · exact e2

theorem moveE_idx {f n t} : ∀ {k}, (∀ j, j < k → t j < n) → moveE f n k (idx n k t) = idx n k (fun j => f (t j))
  | 0, _ => rfl
  | k + 1, h => by
    have a := h k (Nat.lt_succ_self _)
    show moveE f n k (idx n (k + 1) t / n) * n + f (idx n (k + 1) t % n) = _
    rw [idx_div a, idx_mod a, moveE_idx (fun j hj => h j (Nat.lt_succ_of_lt hj))]; rfl
theorem moveE_congr {f f' n} (hn : 0 < n) (h : ∀ l, l < n → f l = f' l) : ∀ k e, moveE f n k e = moveE f' n k e
  | 0, _ => rfl
  | k + 1, e => by show moveE f n k _ * n + f _ = _; rw [moveE_congr hn h k, h _ (Nat.mod_lt _ hn)]; rfl
theorem home_idx {q n} : ∀ (k last : Nat), k ≤ last + 1 → homeDigits q n k last = idx n k (fun j => q * (last + 1 - k + j))
  | 0, _, _ => rfl
  | k + 1, last, h => by
    show homeDigits q n k (last - 1) * n + q * last = _
    cases k with
    | zero => show 0 * n + q * last = 0 * n + q * (last + 1 - 1 + 0); simp
    | succ k =>
      rw [home_idx (k + 1) (last - 1) (by omega)]
      show _ = idx n (k + 1) _ * n + q * (last + 1 - (k + 1 + 1) + (k + 1))
      have : last + 1 - (k + 1 + 1) + (k + 1) = last := by omega
      rw [this]
      rw [idx_congr (n := n) (t' := fun j => q * (last + 1 - (k + 1 + 1) + j)) (fun j hj => ?_)]
      show q * _ = q * _
      congr 2; omega

theorem distinct_idx {q n t} : ∀ {k} {used : List Nat}, (∀ j, j < k → t j < n) → (∀ i j, i < k → j < k → t i / q = t j / q → i = j) →
    (∀ j, j < k → used.contains (t j / q) = false) → distinct q n k (idx n k t) used = true
  | 0, _, _, _, _ => rfl
  | k + 1, used, h, d, u => by
    have a := h k (Nat.lt_succ_self _)
    unfold distinct
    rw [idx_mod a, idx_div a, u k (Nat.lt_succ_self _)]
    apply distinct_idx (fun j hj => h j (Nat.lt_succ_of_lt hj)) (fun i j hi hj => d i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))
    intro j hj
    rw [List.contains_cons, u j (Nat.lt_succ_of_lt hj), Bool.or_false]
    apply (beq_eq_false_iff_ne _ _).2
    intro e
    have := d j k (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self _) e
    omega

/-! ## Arrays -/
theorem rd_ofFn {n : Nat} {f : Fin n → Nat} {i} (h : i < n) : rd (Array.ofFn f) i = f ⟨i, h⟩ := by
  unfold rd; simp only [Array.getD]
  rw [dif_pos (by rw [Array.size_ofFn]; exact h)]
  exact Array.getElem_ofFn f i (by rw [Array.size_ofFn]; exact h)
theorem rd_append (A B : Array Nat) (i) : rd (A ++ B) i = if i < A.size then rd A i else rd B (i - A.size) := by
  have s := Array.size_append A B
  split
  · next h =>
    unfold rd; simp only [Array.getD]
    rw [dif_pos h, dif_pos (by omega)]
    exact Array.get_append_left h
  · next h =>
    by_cases c : i - A.size < B.size
    · unfold rd; simp only [Array.getD]
      rw [dif_pos c, dif_pos (by omega)]
      exact Array.get_append_right (by omega)
    · rw [rd_ge (by omega), rd_ge (by omega)]

theorem gather_ok (n s : Nat) (f : Nat → Nat) : ∀ (r z : Nat) (A : Array Nat), A.size = min (s * z) n → (∀ i, i < A.size → rd A i = f i) →
    (gather (spawnAll n s f r z) A).size = min (s * (z + r)) n ∧ ∀ i, i < (gather (spawnAll n s f r z) A).size → rd (gather (spawnAll n s f r z) A) i = f i
  | 0, z, A, hs, h => ⟨hs, h⟩
  | r + 1, z, A, hs, h => by
    unfold spawnAll gather
    rw [show z + (r + 1) = z + 1 + r by omega]
    have m : s * (z + 1) = s * z + s := rfl
    apply gather_ok n s f r (z + 1)
    · rw [Array.size_append, hs]; simp only [Task.spawn, Array.size_ofFn]; omega
    · intro i hi
      rw [Array.size_append] at hi
      simp only [Task.spawn, Array.size_ofFn] at hi
      rw [rd_append]
      split
      · next c => exact h i c
      · next c =>
        have : i - A.size < min s (n - s * z) := by omega
        simp only [Task.spawn]
        rw [rd_ofFn this]
        show f (s * z + (i - A.size)) = f i
        congr 1; omega
theorem rd_buildA {n f i} (h : i < n) : rd (buildA n f) i = f i := by
  have := gather_ok n ((n + 63) / 64) f 64 0 (Array.mkEmpty n) (by show 0 = _; omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
  apply this.2
  rw [this.1]; omega
theorem size_buildA {n f} : (buildA n f).size = n := by
  have := gather_ok n ((n + 63) / 64) f 64 0 (Array.mkEmpty n) (by show 0 = _; omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
  show (gather _ _).size = n
  rw [this.1]; omega
end Megaminx
