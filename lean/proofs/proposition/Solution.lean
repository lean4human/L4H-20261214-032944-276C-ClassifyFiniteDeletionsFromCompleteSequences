import Target
import BinaryDeletion
import FibonacciDeletion
import DeletionExtension

private theorem completeSequence_good_parameters (m n : ℕ) (bound : m < n) (small : m ≤ 1) :
    ∃ a : ℕ → ℕ, Monotone a ∧
      (∀ removed : Finset ℕ, removed.card = m → deletionComplete a removed) ∧
      (∀ removed : Finset ℕ, removed.card = n → ¬ deletionComplete a removed) := by
  have cases : m = 0 ∨ m = 1 := by omega
  rcases cases with rfl | rfl
  · exact binaryDeletion_threshold n bound
  · exact fibonacciDeletion_threshold n bound

private theorem completeSequence_frozen_of_exclusion
    (exclusion : ∀ a : ℕ → ℕ, Monotone a →
      (∀ removed : Finset ℕ, removed.card = 2 → deletionComplete a removed) →
      ∀ n : ℕ, ∃ removed : Finset ℕ, removed.card = n ∧ deletionComplete a removed) :
    wishpool_target_prop := by
  change ∀ m n : ℕ, m < n →
    ((∃ a : ℕ → ℕ, Monotone a ∧
      (∀ removed : Finset ℕ, removed.card = m → deletionComplete a removed) ∧
      (∀ removed : Finset ℕ, removed.card = n → ¬ deletionComplete a removed)) ↔ m ≤ 1)
  intro m n ordering
  refine ⟨?_, completeSequence_good_parameters m n ordering⟩
  rintro ⟨a, mono, keeps, fails⟩
  by_contra! tooMany
  have pairs : ∀ pair : Finset ℕ, pair.card = 2 → deletionComplete a pair := by
    intro pair size
    obtain ⟨larger, subset, largerSize⟩ :=
      Infinite.exists_superset_card_eq pair m (by rw [size]; omega)
    exact deletionComplete_mono subset (keeps larger largerSize)
  obtain ⟨removed, card, complete⟩ := exclusion a mono pairs n
  exact fails removed card complete

theorem wishpool_solution : wishpool_target_prop :=
  completeSequence_frozen_of_exclusion deletion_exclusion
