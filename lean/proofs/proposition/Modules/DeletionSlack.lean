import PrefixIntervals

open scoped BigOperators

private theorem deletionPrefix_mem {D : Finset ℕ} {k i : ℕ} :
    i ∈ deletionPrefix D k ↔ i < k ∧ i ∉ D := by
  simp [deletionPrefix]

theorem deletionSlack_of_single_deletions {a : ℕ → ℕ} (monotone : Monotone a)
    (unbounded : ∀ C, ∃ j, C ≤ a j)
    (single : ∀ j, deletionComplete a {j}) :
    ∀ C, ∃ N, ∀ k ≥ N, a k + C ≤ (Finset.range k).sum a := by
  intro C
  obtain ⟨j, hj⟩ := unbounded (C + 1)
  obtain ⟨threshold, cover⟩ := single j
  obtain ⟨u, hu⟩ := unbounded threshold
  let i := max u j + 1
  have iAfter : j < i := by have := le_max_right u j; dsimp [i]; omega
  have iBig : threshold ≤ a i := hu.trans (monotone (by have := le_max_left u j; dsimp [i]; omega))
  refine ⟨i + 1, fun k hk => ?_⟩
  let retained := (deletionPrefix {j} k).sum a
  have iMem : i ∈ deletionPrefix {j} k :=
    deletionPrefix_mem.mpr ⟨by omega, by simp [show i ≠ j by omega]⟩
  have one : ({i} : Finset ℕ) ⊆ deletionPrefix {j} k :=
    Finset.singleton_subset_iff.mpr iMem
  have iLe : a i ≤ retained := by
    simpa [retained] using Finset.sum_le_sum_of_subset (f := a) one
  have below : threshold ≤ retained + 1 := by omega
  obtain ⟨chosen, avoids, total⟩ := cover (retained + 1) below
  have next : a k ≤ retained + 1 := by
    by_contra! tooBig
    have chosenSub : chosen ⊆ deletionPrefix {j} k := by
      intro v hv
      apply deletionPrefix_mem.mpr
      refine ⟨?_, (Finset.disjoint_left.mp avoids hv)⟩
      by_contra! vLate
      have part : a v ≤ chosen.sum a := by
        simpa using Finset.sum_le_sum_of_subset (f := a) (Finset.singleton_subset_iff.mpr hv)
      have cmp := monotone vLate
      omega
    have sumBound : chosen.sum a ≤ retained := Finset.sum_le_sum_of_subset chosenSub
    omega
  have eraseEq : deletionPrefix {j} k = (Finset.range k).erase j := by
    unfold deletionPrefix
    simpa only [Finset.mem_singleton] using Finset.filter_ne' (Finset.range k) j
  have sumEq : retained + a j = (Finset.range k).sum a := by
    dsimp [retained]
    rw [eraseEq]
    exact Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by omega))
  omega
