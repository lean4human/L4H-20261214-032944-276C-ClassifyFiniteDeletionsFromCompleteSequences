import DeletionReindex

open scoped BigOperators

theorem missing_pair_after_single_gap {b : ℕ → ℕ} {T k i j C x d : ℕ}
    (early : i < k) (late : k ≤ j) (large : 2*T + C < b i)
    (cover : ∀ y, T ≤ y → y+T ≤ centralPrefixSum b ∅ k →
      centralPrefixRepresents b ∅ k y)
    (miss : ¬ centralRepresents b {j} x) (xLarge : T+C ≤ x) (shift : d ≤ C) :
    ¬ centralRepresents b {i,j} (x - T - d) := by
  classical
  rintro ⟨s, avoids, total⟩
  let earlyTerms := s.filter (· < k)
  let tail := s.filter (fun q => ¬ q < k)
  let q := tail.sum b
  let S := centralPrefixSum b ∅ k
  have balance : earlyTerms.sum b + q = s.sum b :=
    Finset.sum_filter_add_sum_filter_not s (· < k) b
  have noI : i ∉ s := fun hi =>
    Finset.disjoint_left.mp avoids hi (by simp)
  have noJ : j ∉ s := fun hj =>
    Finset.disjoint_left.mp avoids hj (by simp)
  have prefixSub : earlyTerms ⊆ (Finset.range k).erase i := by
    intro r hr
    obtain ⟨inS, lo⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_erase.mpr ⟨fun eq => noI (eq ▸ inS), Finset.mem_range.mpr lo⟩
  have preBound : earlyTerms.sum b ≤ ((Finset.range k).erase i).sum b :=
    Finset.sum_le_sum_of_subset (f := b) prefixSub
  have eraseSum : ((Finset.range k).erase i).sum b + b i = S := by
    simpa [S, centralPrefixSum, deletionPrefix] using
      Finset.sum_erase_add (Finset.range k) b (Finset.mem_range.mpr early)
  have yLo : T ≤ x - q := by omega
  have beyond : S < (x - q) + T := by
    by_contra! h
    obtain ⟨front, frontSub, frontSum⟩ := cover (x - q) yLo h
    have frontBefore : ∀ p ∈ front, p < k := by
      intro p hp
      simpa [deletionPrefix] using frontSub hp
    have tailAfter : ∀ p ∈ tail, k ≤ p := by
      intro p hp
      exact Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
    have disjoint : Disjoint front tail := by
      rw [Finset.disjoint_left]
      exact fun p frontMem tailMem =>
        (Nat.not_lt_of_ge (tailAfter p tailMem)) (frontBefore p frontMem)
    have combinedAvoid : Disjoint (front ∪ tail) {j} := by
      rw [Finset.disjoint_left]
      intro p hp alone
      have e : p = j := Finset.mem_singleton.mp alone
      subst p
      rcases Finset.mem_union.mp hp with frontJ | tailJ
      · exact (Nat.not_lt_of_ge late) (frontBefore j frontJ)
      · exact noJ (Finset.mem_filter.mp tailJ).1
    have combinedSum : (front ∪ tail).sum b = x := by
      rw [Finset.sum_union disjoint, frontSum]
      change x - q + q = x
      omega
    exact miss ⟨front ∪ tail, combinedAvoid, combinedSum⟩
  omega

theorem deletion_extension_unbounded {a : ℕ → ℕ} (mono : Monotone a)
    (unbounded : ∀ v, ∃ i, v ≤ a i)
    (pairs : ∀ E : Finset ℕ, E.card = 2 → deletionComplete a E)
    {D : Finset ℕ} (completeD : deletionComplete a D) :
    ∃ j ∉ D, deletionComplete a (insert j D) := by
  classical
  let f := retainedIndex D
  let b := a ∘ f
  have fMono : StrictMono f := retainedIndex_strictMono D
  have bMono : Monotone b := mono.comp fMono.monotone
  have bUnbounded : ∀ v, ∃ i, v ≤ b i := by
    intro v
    obtain ⟨i, val⟩ := unbounded v
    exact ⟨i, val.trans (mono (fMono.id_le i))⟩
  have singles : ∀ j, deletionComplete a {j} := by
    intro j
    apply deletionComplete_mono (more := {j, j+1}) (by simp)
    exact pairs _ (by simp)
  have originalSlack := deletionSlack_of_single_deletions mono unbounded singles
  have bComplete : deletionComplete b ∅ := by
    apply retained_complete_iff.mpr
    simpa using completeD
  obtain ⟨T₀, cover⟩ := bComplete
  let T := T₀ + 1
  have smallCover : ∀ x ≥ T, centralRepresents b ∅ x :=
    fun x xT => cover x (by dsimp [T] at xT; omega)
  obtain ⟨k₀, central⟩ := centralPrefix_unbounded_central_interval bMono bUnbounded
    (by dsimp [T]; omega) smallCover (retained_prefix_slack originalSlack)
  let C := D.sum a
  obtain ⟨i, term⟩ := bUnbounded (2*T + C+1)
  let k := max k₀ (i+1)
  let j := k
  have hi : i < k := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have chosenPrefix := central k (le_max_left _ _)
  have excluded : f j ∉ D := retainedIndex_not_mem D j
  refine ⟨f j, excluded, ?_⟩
  by_contra cannotExtend
  have bIncomplete : ¬ deletionComplete b {j} := by
    intro complete
    have fromRetained := retained_complete_iff.mp complete
    apply cannotExtend
    change deletionComplete a (D ∪ ({j} : Finset ℕ).map f) at fromRetained
    have eq : D ∪ ({j} : Finset ℕ).map f = insert (f j) D := by
      ext z
      simp only [Finset.map_singleton, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact or_comm
    exact eq ▸ fromRetained
  have twoDistinct : f i ≠ f j := Nat.ne_of_lt (fMono hi)
  obtain ⟨threshold, pairCover⟩ := pairs {f i, f j} (by simp [twoDistinct])
  obtain ⟨x, xBig, xMissing⟩ : ∃ x ≥ threshold + T + C, ¬ centralRepresents b {j} x := by
    by_contra! allCovered
    exact bIncomplete ⟨threshold + T + C, allCovered⟩
  obtain ⟨rep, avoids, repSum⟩ := pairCover (x-T) (by omega)
  let kept := rep \ D
  let restored := rep ∩ D
  have sub : restored ⊆ rep := Finset.inter_subset_left
  have split :
      (rep \ restored).sum a + restored.sum a = rep.sum a := Finset.sum_sdiff (f := a) sub
  have diffEq : rep \ restored = kept := by
    ext z
    by_cases hz : z ∈ rep <;> simp [restored, kept, hz]
  rw [diffEq] at split
  have restoredBound : restored.sum a ≤ C :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have pairMap : ({i,j} : Finset ℕ).map f = {f i,f j} := by simp
  have keptAvoid : Disjoint kept (D ∪ ({i,j} : Finset ℕ).map f) := by
    rw [pairMap, Finset.disjoint_left]
    intro z hz h
    obtain ⟨inRep, awayD⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp h with hD | hPair
    · exact awayD hD
    · exact Finset.disjoint_left.mp avoids inRep hPair
  have keptRep : centralRepresents a (D ∪ ({i,j} : Finset ℕ).map f) (x - T - restored.sum a) :=
    ⟨kept, keptAvoid, by omega⟩
  have bRep : centralRepresents b {i,j} (x - T - restored.sum a) :=
    retained_representation_iff.mpr keptRep
  exact missing_pair_after_single_gap hi le_rfl (by omega) chosenPrefix xMissing
    (by omega) restoredBound bRep

private theorem bounded_monotone_plateau {a : ℕ → ℕ} (mono : Monotone a)
    (bound : ℕ) (bounded : ∀ i, a i ≤ bound) : ∃ k, ∀ i ≥ k, a i = a k := by
  induction bound with
  | zero =>
    refine ⟨0, ?_⟩
    intro i _
    have := bounded i
    have := bounded 0
    omega
  | succ bound ih =>
    by_cases top : ∃ i, a i = bound + 1
    · obtain ⟨i, top⟩ := top
      refine ⟨i, fun j hj => ?_⟩
      have := mono hj
      have := bounded j
      omega
    · apply ih
      intro i
      have notTop : a i ≠ bound + 1 := fun h => top ⟨i,h⟩
      have := bounded i
      omega

theorem deletion_complete_of_plateau {a : ℕ → ℕ} {k : ℕ}
    (plateau : ∀ i ≥ k, a i = a k) (complete : deletionComplete a ∅) (n : ℕ) :
    ∃ D : Finset ℕ, D.card = n ∧ deletionComplete a D := by
  classical
  let D := Finset.Ico k (k+n)
  have size : D.card = n := by simp [D, Nat.card_Ico]
  let shift : ℕ → ℕ := fun i => if i < k then i else i+n
  have shiftInj : Function.Injective shift := by
    intro i j h
    dsimp [shift] at h
    split at h <;> split at h <;> omega
  let f : ℕ ↪ ℕ := ⟨shift, shiftInj⟩
  have disj : ∀ i, f i ∉ D := by
    intro i hi
    have inRange := Finset.mem_Ico.mp hi
    change k ≤ shift i ∧ shift i < k+n at inRange
    dsimp [shift] at inRange
    split at inRange <;> omega
  have same : ∀ i, a (f i) = a i := by
    intro i
    change a (shift i) = a i
    dsimp [shift]
    split
    · rfl
    · rename_i ge
      rw [plateau (i+n) (by omega), plateau i (by omega)]
  obtain ⟨threshold, covers⟩ := complete
  refine ⟨D, size, threshold, ?_⟩
  intro x hx
  obtain ⟨chosen, _, total⟩ := covers x hx
  refine ⟨chosen.map f, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact disj i
  · rw [Finset.sum_map]
    simp only [same, total]

theorem deletion_exclusion (a : ℕ → ℕ) (mono : Monotone a)
    (pairs : ∀ removed : Finset ℕ, removed.card = 2 → deletionComplete a removed) :
    ∀ n : ℕ, ∃ removed : Finset ℕ, removed.card = n ∧ deletionComplete a removed := by
  have complete : deletionComplete a ∅ :=
    deletionComplete_mono (Finset.empty_subset _) (pairs {0,1} (by decide))
  by_cases unbounded : ∀ v, ∃ i, v ≤ a i
  · intro n
    induction n with
    | zero => exact ⟨∅, by simp, complete⟩
    | succ n ih =>
      obtain ⟨D, hD, completeD⟩ := ih
      obtain ⟨j, new, extension⟩ := deletion_extension_unbounded mono unbounded pairs completeD
      exact ⟨insert j D, by rw [Finset.card_insert_of_notMem new, hD], extension⟩
  · push Not at unbounded
    obtain ⟨bound, boundAll⟩ := unbounded
    obtain ⟨k, plateau⟩ := bounded_monotone_plateau mono bound (fun i => (boundAll i).le)
    exact deletion_complete_of_plateau plateau complete
