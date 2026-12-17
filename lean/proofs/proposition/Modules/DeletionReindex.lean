import CentralIntervals
import DeletionSlack
import Mathlib.Data.Nat.Nth

open scoped BigOperators

theorem retained_indices_infinite (D : Finset ℕ) : (Set.ofPred (fun i => i ∉ D)).Infinite := by
  have eq : Set.ofPred (fun i => i ∉ D) = Set.univ \ (D : Set ℕ) := by
    ext i
    change i ∉ D ↔ i ∈ Set.univ \ (D : Set ℕ)
    simp
  rw [eq]
  exact Set.infinite_univ.sdiff (Finset.finite_toSet D)

noncomputable def retainedIndex (D : Finset ℕ) : ℕ ↪ ℕ :=
  ⟨Nat.nth (fun i => i ∉ D), Nat.nth_injective (retained_indices_infinite D)⟩

theorem retainedIndex_strictMono (D : Finset ℕ) : StrictMono (retainedIndex D) :=
  Nat.nth_strictMono (retained_indices_infinite D)

theorem retainedIndex_not_mem (D : Finset ℕ) (i : ℕ) : retainedIndex D i ∉ D :=
  Nat.nth_mem_of_infinite (retained_indices_infinite D) i

theorem retainedIndex_surj {D : Finset ℕ} {i : ℕ} (hi : i ∉ D) :
    ∃ j, retainedIndex D j = i := Nat.subset_range_nth hi

theorem retained_prefix_map (D : Finset ℕ) (k : ℕ) :
    (Finset.range k).map (retainedIndex D) = deletionPrefix D (retainedIndex D k) := by
  ext i
  constructor
  · intro chosen
    obtain ⟨j, jMem, rfl⟩ := Finset.mem_map.mp chosen
    have jLt := Finset.mem_range.mp jMem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((retainedIndex_strictMono D) jLt),
      retainedIndex_not_mem D j⟩
  · intro kept
    obtain ⟨iRange, iAvoid⟩ := Finset.mem_filter.mp kept
    obtain ⟨j, rfl⟩ := retainedIndex_surj iAvoid
    exact Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr
      ((retainedIndex_strictMono D).lt_iff_lt.mp (Finset.mem_range.mp iRange)), rfl⟩

theorem retained_representation_iff {a : ℕ → ℕ} {D E : Finset ℕ} {x : ℕ} :
    centralRepresents (a ∘ retainedIndex D) E x ↔
      centralRepresents a (D ∪ E.map (retainedIndex D)) x := by
  let f := retainedIndex D
  constructor
  · rintro ⟨chosen, avoids, total⟩
    use chosen.map f
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      intro hiBoth
      rcases Finset.mem_union.mp hiBoth with hiD | hiE
      · exact retainedIndex_not_mem D j hiD
      · obtain ⟨k, hk, eq⟩ := Finset.mem_map.mp hiE
        exact Finset.disjoint_left.mp avoids hj (f.injective eq ▸ hk)
    · simpa only [Finset.sum_map, Function.comp_apply] using total
  · rintro ⟨chosen, avoids, total⟩
    let pre := chosen.preimage f f.injective.injOn
    have mapPre : pre.map f = chosen := by
      ext i
      constructor
      · intro h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_preimage.mp hj
      · intro hi
        have awayD : i ∉ D :=
          fun hd => Finset.disjoint_left.mp avoids hi (Finset.mem_union_left _ hd)
        obtain ⟨j, rfl⟩ := retainedIndex_surj awayD
        exact Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hi, rfl⟩
    refine ⟨pre, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro i hi iE
      exact Finset.disjoint_left.mp avoids (Finset.mem_preimage.mp hi)
        (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, iE, rfl⟩))
    · rw [← mapPre, Finset.sum_map] at total
      exact total

theorem retained_complete_iff {a : ℕ → ℕ} {D E : Finset ℕ} :
    deletionComplete (a ∘ retainedIndex D) E ↔
      deletionComplete a (D ∪ E.map (retainedIndex D)) := by
  constructor <;> rintro ⟨threshold, covers⟩ <;> refine ⟨threshold, ?_⟩
  · exact fun x hx => retained_representation_iff.mp (covers x hx)
  · exact fun x hx => retained_representation_iff.mpr (covers x hx)

theorem retained_prefix_slack {a : ℕ → ℕ} {D : Finset ℕ}
    (original : ∀ C, ∃ N, ∀ k ≥ N, a k + C ≤ (Finset.range k).sum a) :
    ∀ C, ∃ N, ∀ k ≥ N, (a ∘ retainedIndex D) k + C ≤
      centralPrefixSum (a ∘ retainedIndex D) ∅ k := by
  intro C
  obtain ⟨N, slack⟩ := original (D.sum a + C)
  refine ⟨N, ?_⟩
  intro k hk
  let j := retainedIndex D k
  have kj : k ≤ j := (retainedIndex_strictMono D).id_le k
  have atJ := slack j (hk.trans kj)
  have sub : D ∩ Finset.range j ⊆ Finset.range j := Finset.inter_subset_right
  have split :
      ((Finset.range j) \ (D ∩ Finset.range j)).sum a +
        (D ∩ Finset.range j).sum a = (Finset.range j).sum a := Finset.sum_sdiff (f := a) sub
  have interLe : (D ∩ Finset.range j).sum a ≤ D.sum a :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_left
  have prefixEq : (Finset.range j) \ (D ∩ Finset.range j) = deletionPrefix D j := by
    ext i
    by_cases h : i ∈ Finset.range j <;> simp [deletionPrefix, h]
  rw [prefixEq, ← retained_prefix_map D k, Finset.sum_map] at split
  change a j + C ≤ centralPrefixSum (a ∘ retainedIndex D) ∅ k
  suffices a j + C ≤ (Finset.range k).sum (a ∘ retainedIndex D) by
    simpa [centralPrefixSum, deletionPrefix] using this
  change (Finset.range k).sum (a ∘ retainedIndex D) +
    (D ∩ Finset.range j).sum a = (Finset.range j).sum a at split
  omega
