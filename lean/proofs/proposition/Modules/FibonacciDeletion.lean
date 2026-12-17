import PrefixIntervals
import Mathlib.Data.Nat.Fib.Basic

open scoped BigOperators

def deletionFib (k : ℕ) : ℕ := Nat.fib (k + 1)

private theorem deletionFib_mono : Monotone deletionFib :=
  fun _ _ h => Nat.fib_mono (Nat.add_le_add_right h 1)

private theorem deletionFib_pos (k : ℕ) : 0 < deletionFib k :=
  Nat.fib_pos.mpr (by omega)

private theorem deletionFib_two (k : ℕ) :
    deletionFib (k + 2) = deletionFib k + deletionFib (k + 1) := by
  unfold deletionFib
  exact Nat.fib_add_two (n := k + 1)

private theorem deletionFib_sum (k : ℕ) :
    (∑ i ∈ Finset.range k, deletionFib i) + 1 = deletionFib (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, deletionFib_two]
    omega

private theorem deletionFib_removed_sum {k j : ℕ} (hj : j < k) :
    (deletionPrefix {j} k).sum deletionFib + deletionFib j + 1 = deletionFib (k + 1) := by
  rw [deletionPrefix, show ((Finset.range k).filter fun i => i ∉ ({j} : Finset ℕ)) =
      (Finset.range k).erase j by
    simp only [Finset.mem_singleton]
    exact Finset.filter_ne' _ _]
  rw [Finset.sum_erase_add _ _ (Finset.mem_range.mpr hj)]
  exact deletionFib_sum k

private theorem deletionFib_step (j k : ℕ) (absent : k ∉ ({j} : Finset ℕ)) :
    deletionFib k ≤ (deletionPrefix {j} k).sum deletionFib + 1 := by
  have ne : k ≠ j := by simpa using absent
  by_cases order : j < k
  · have index : j ≤ k - 1 := by omega
    have smaller := deletionFib_mono index
    have relation := deletionFib_two (k - 1)
    have hk : k - 1 + 1 = k := by omega
    have hk' : k - 1 + 2 = k + 1 := by omega
    rw [hk, hk'] at relation
    have equal := deletionFib_removed_sum order
    omega
  · have same : deletionPrefix {j} k = Finset.range k := by
      ext i
      simp only [deletionPrefix, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
      omega
    rw [same, deletionFib_sum]
    exact deletionFib_mono (by omega)

private theorem deletionFib_growth (k : ℕ) : k + 1 ≤ deletionFib (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [deletionFib_two]
    have := deletionFib_pos k
    omega

private theorem deletionFib_complete_single (j : ℕ) : deletionComplete deletionFib {j} := by
  apply deletionComplete_of_prefix_covers _ _ (deletionFib_step j)
  intro x
  let k := max x j + 1
  refine ⟨k + 2, ?_⟩
  have kMem : k + 1 ∈ deletionPrefix {j} (k + 2) := by
    have hj : j ≤ max x j := le_max_right _ _
    simp only [deletionPrefix, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
    dsimp [k]
    omega
  have incl : ({k + 1} : Finset ℕ) ⊆ deletionPrefix {j} (k + 2) :=
    Finset.singleton_subset_iff.mpr kMem
  have hSum := Finset.sum_le_sum_of_subset (f := deletionFib) incl
  rw [Finset.sum_singleton] at hSum
  exact (show x ≤ k + 1 by have := le_max_left x j; dsimp [k]; omega).trans
    ((deletionFib_growth k).trans hSum)

private theorem deletionFib_missing {i j : ℕ} (order : i < j) (t : ℕ) :
    ∀ chosen : Finset ℕ, Disjoint chosen {i, j} →
      chosen.sum deletionFib ≠ deletionFib (j + 2*t + 1) - 1 := by
  induction t with
  | zero =>
    intro chosen avoids equal
    have same : j + 2 * 0 + 1 = j + 1 := by omega
    rw [same] at equal
    have sub : chosen ⊆ deletionPrefix {i} j := by
      intro k hk
      have hne := (Finset.disjoint_left.mp avoids hk)
      have notI : k ≠ i := by intro h; exact hne (by simp [h])
      have notJ : k ≠ j := by intro h; exact hne (by simp [h])
      have lt : k < j + 1 := by
        by_contra! ge
        have val := deletionFib_mono ge
        have inSum : deletionFib k ≤ chosen.sum deletionFib := by
          simpa using Finset.sum_le_sum_of_subset (f := deletionFib) (Finset.singleton_subset_iff.mpr hk)
        have pos := deletionFib_pos (j + 1)
        omega
      simp only [deletionPrefix, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
      exact ⟨by omega, notI⟩
    have bounds := Finset.sum_le_sum_of_subset (f := deletionFib) sub
    change chosen.sum deletionFib ≤ (deletionPrefix {i} j).sum deletionFib at bounds
    have maxSum := deletionFib_removed_sum order
    have pos := deletionFib_pos i
    omega
  | succ t ih =>
    intro chosen avoids equal
    let s := j + 2 * (t + 1)
    change chosen.sum deletionFib = deletionFib (s + 1) - 1 at equal
    have small (k : ℕ) (hk : k ∈ chosen) : k < s + 1 := by
      by_contra! ge
      have val := deletionFib_mono ge
      have inSum : deletionFib k ≤ chosen.sum deletionFib := by
        simpa using Finset.sum_le_sum_of_subset (f := deletionFib) (Finset.singleton_subset_iff.mpr hk)
      have pos := deletionFib_pos (s + 1)
      omega
    have sChosen : s ∈ chosen := by
      by_contra absent
      have sub : chosen ⊆ deletionPrefix {i} s := by
        intro k hk
        have hne := (Finset.disjoint_left.mp avoids hk)
        have notI : k ≠ i := by intro h; exact hne (by simp [h])
        have notS : k ≠ s := fun h => absent (h ▸ hk)
        simp only [deletionPrefix, Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
        exact ⟨by have := small k hk; omega, notI⟩
      have bounds := Finset.sum_le_sum_of_subset (f := deletionFib) sub
      change chosen.sum deletionFib ≤ (deletionPrefix {i} s).sum deletionFib at bounds
      have is : i < s := by dsimp [s]; omega
      have maxSum := deletionFib_removed_sum is
      have pos := deletionFib_pos i
      omega
    have prior : (chosen.erase s).sum deletionFib + deletionFib s = chosen.sum deletionFib :=
      Finset.sum_erase_add _ _ sChosen
    have recurrence := deletionFib_two (j + 2*t + 1)
    have sEq : j + 2*t + 1 + 1 = s := by dsimp [s]; omega
    have sSuccEq : j + 2*t + 1 + 2 = s + 1 := by dsimp [s]; omega
    rw [sEq, sSuccEq] at recurrence
    have new : (chosen.erase s).sum deletionFib = deletionFib (j + 2*t + 1) - 1 := by omega
    exact ih _ (avoids.mono_left (Finset.erase_subset _ _)) new

private theorem deletionFib_incomplete_pair {i j : ℕ} (order : i < j) :
    ¬ deletionComplete deletionFib {i, j} := by
  rintro ⟨bound, complete⟩
  have grow := deletionFib_growth (j + 2*bound)
  have late : bound ≤ deletionFib (j + 2*bound + 1) - 1 := by omega
  obtain ⟨chosen, avoids, equal⟩ := complete _ late
  exact deletionFib_missing order bound chosen avoids equal

theorem fibonacciDeletion_threshold (n : ℕ) (greater : 1 < n) :
    ∃ a : ℕ → ℕ, Monotone a ∧
      (∀ removed : Finset ℕ, removed.card = 1 → deletionComplete a removed) ∧
      (∀ removed : Finset ℕ, removed.card = n → ¬ deletionComplete a removed) := by
  refine ⟨deletionFib, deletionFib_mono, ?_, ?_⟩
  · intro removed size
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp size
    exact deletionFib_complete_single j
  · intro removed size complete
    obtain ⟨i, hi, j, hj, distinct⟩ := Finset.one_lt_card.mp (size ▸ greater)
    rcases lt_or_gt_of_ne distinct with h | h
    · exact deletionFib_incomplete_pair h (deletionComplete_mono
        (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩) complete)
    · exact deletionFib_incomplete_pair h (deletionComplete_mono
        (Finset.insert_subset_iff.mpr ⟨hj, Finset.singleton_subset_iff.mpr hi⟩) complete)
