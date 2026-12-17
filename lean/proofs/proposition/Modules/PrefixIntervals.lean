import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

open scoped BigOperators

def deletionComplete (a : ℕ → ℕ) (removed : Finset ℕ) : Prop :=
  ∃ threshold : ℕ, ∀ k : ℕ, threshold ≤ k →
    ∃ chosen : Finset ℕ, Disjoint chosen removed ∧ Finset.sum chosen a = k

def deletionPrefix (removed : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => i ∉ removed)

theorem deletionPrefix_succ_of_mem (removed : Finset ℕ) {k : ℕ} (hk : k ∈ removed) :
    deletionPrefix removed (k + 1) = deletionPrefix removed k := by
  simp [deletionPrefix, Finset.range_add_one, Finset.filter_insert, hk]

theorem deletionPrefix_succ_of_notMem (removed : Finset ℕ) {k : ℕ} (hk : k ∉ removed) :
    deletionPrefix removed (k + 1) = insert k (deletionPrefix removed k) := by
  simp [deletionPrefix, Finset.range_add_one, Finset.filter_insert, hk]

theorem deletionPrefix_disjoint (removed : Finset ℕ) (k : ℕ) :
    Disjoint (deletionPrefix removed k) removed := by
  rw [Finset.disjoint_left]
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem deletionPrefix_covers (a : ℕ → ℕ) (removed : Finset ℕ)
    (step : ∀ i, i ∉ removed → a i ≤ (deletionPrefix removed i).sum a + 1)
    (k x : ℕ) (hx : x ≤ (deletionPrefix removed k).sum a) :
    ∃ chosen ⊆ deletionPrefix removed k, chosen.sum a = x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa [deletionPrefix] using hx
    exact ⟨∅, Finset.empty_subset _, by simp [this]⟩
  | succ k ih =>
    by_cases hk : k ∈ removed
    · rw [deletionPrefix_succ_of_mem removed hk] at hx ⊢
      exact ih x hx
    · rw [deletionPrefix_succ_of_notMem removed hk] at hx ⊢
      have kAbsent : k ∉ deletionPrefix removed k := by simp [deletionPrefix]
      rw [Finset.sum_insert kAbsent] at hx
      change x ≤ a k + (deletionPrefix removed k).sum a at hx
      by_cases low : x ≤ (deletionPrefix removed k).sum a
      · obtain ⟨chosen, hchosen, hsum⟩ := ih x low
        exact ⟨chosen, hchosen.trans (Finset.subset_insert _ _), hsum⟩
      · have canSubtract : a k ≤ x := by have := step k hk; omega
        obtain ⟨chosen, hchosen, hsum⟩ := ih (x - a k) (by omega)
        have out : k ∉ chosen := fun h => kAbsent (hchosen h)
        exact ⟨insert k chosen, Finset.insert_subset_insert _ hchosen, by
          rw [Finset.sum_insert out, hsum]
          omega⟩

theorem deletionComplete_of_prefix_covers (a : ℕ → ℕ) (removed : Finset ℕ)
    (step : ∀ i, i ∉ removed → a i ≤ (deletionPrefix removed i).sum a + 1)
    (unbounded : ∀ x, ∃ k, x ≤ (deletionPrefix removed k).sum a) :
    deletionComplete a removed := by
  refine ⟨0, fun x _ => ?_⟩
  obtain ⟨k, hk⟩ := unbounded x
  obtain ⟨set, sub, sum⟩ := deletionPrefix_covers a removed step k x hk
  exact ⟨set, (deletionPrefix_disjoint removed k).mono_left sub, sum⟩

theorem deletionComplete_mono {a : ℕ → ℕ} {removed more : Finset ℕ}
    (hsubset : removed ⊆ more) (h : deletionComplete a more) :
    deletionComplete a removed := by
  obtain ⟨bound, cover⟩ := h
  refine ⟨bound, fun x hx => ?_⟩
  obtain ⟨chosen, disjoint, equal⟩ := cover x hx
  exact ⟨chosen, disjoint.mono_right hsubset, equal⟩
