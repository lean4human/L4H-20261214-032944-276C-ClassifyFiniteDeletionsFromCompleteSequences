import PrefixIntervals
import Mathlib.Algebra.BigOperators.Ring.Nat

open scoped BigOperators

private theorem binarySum (k : ℕ) : (∑ i ∈ Finset.range k, (2 : ℕ)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem binaryComplete : deletionComplete (fun i => 2^i) ∅ := by
  apply deletionComplete_of_prefix_covers
  · intro i _
    simpa [deletionPrefix] using (binarySum i).ge
  · intro x
    refine ⟨x, ?_⟩
    have lower (k : ℕ) : k + 1 ≤ (2 : ℕ)^k := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        omega
    have h := binarySum x
    have hl := lower x
    simp only [deletionPrefix, Finset.notMem_empty, not_false_eq_true, Finset.filter_true]
    omega

private theorem binaryIncomplete (removed : Finset ℕ) {j : ℕ} (hj : j ∈ removed) :
    ¬ deletionComplete (fun i => 2^i) removed := by
  rintro ⟨bound, cover⟩
  let modulus := (2 : ℕ)^(j + 1)
  let residue := (2 : ℕ)^j
  have modulusRel : modulus = 2 * residue := by simp [modulus, residue, pow_succ, mul_comm]
  have pos : 0 < residue := by dsimp [residue]; positivity
  obtain ⟨chosen, avoided, equal⟩ := cover (residue + bound * modulus) (by
    have hm : 1 ≤ modulus := by omega
    have h := Nat.mul_le_mul_left bound hm
    omega)
  have absent : j ∉ chosen := fun h => (Finset.disjoint_left.mp avoided h) hj
  let low := (chosen.filter (fun i => i < j)).sum (fun i => 2^i)
  let high := (chosen.filter (fun i => ¬ i < j)).sum (fun i => 2^i)
  have lowlt : low < residue := by
    have l : low ≤ ∑ i ∈ Finset.range j, (2 : ℕ)^i := by
      apply Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    have h := binarySum j
    change _ = residue at h
    omega
  have highDvd : modulus ∣ high := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨inChosen, notlt⟩ := Finset.mem_filter.mp hi
    have ne : i ≠ j := fun e => absent (e ▸ inChosen)
    exact pow_dvd_pow 2 (show j + 1 ≤ i by omega)
  have split : low + high = chosen.sum (fun i => 2^i) :=
    Finset.sum_filter_add_sum_filter_not chosen (fun i => i < j) (fun i => 2^i)
  have congruence := congrArg (fun v : ℕ => v % modulus) (split.trans equal)
  have highZero := Nat.mod_eq_zero_of_dvd highDvd
  rw [Nat.add_mod, highZero, add_zero, Nat.mod_mod,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show low < modulus by omega),
      Nat.mod_eq_of_lt (show residue < modulus by omega)] at congruence
  omega

theorem binaryDeletion_threshold (n : ℕ) (positive : 0 < n) :
    ∃ a : ℕ → ℕ, Monotone a ∧
      (∀ removed : Finset ℕ, removed.card = 0 → deletionComplete a removed) ∧
      (∀ removed : Finset ℕ, removed.card = n → ¬ deletionComplete a removed) := by
  refine ⟨fun i => 2^i, fun i j h => Nat.pow_le_pow_right (by decide) h, ?_, ?_⟩
  · intro removed size
    have empty := Finset.card_eq_zero.mp size
    rw [empty]
    exact binaryComplete
  · intro removed size
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (size ▸ positive)
    exact binaryIncomplete removed hj
