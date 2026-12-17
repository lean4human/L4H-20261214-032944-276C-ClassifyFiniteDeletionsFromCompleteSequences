import PrefixIntervals

open scoped BigOperators

def centralPrefixSum (a : ℕ → ℕ) (removed : Finset ℕ) (n : ℕ) : ℕ :=
  (deletionPrefix removed n).sum a

def centralPrefixRepresents (a : ℕ → ℕ) (removed : Finset ℕ) (n x : ℕ) : Prop :=
  ∃ chosen ⊆ deletionPrefix removed n, chosen.sum a = x

private theorem deletionPrefix_mono (removed : Finset ℕ) : Monotone (deletionPrefix removed) := by
  intro m n hmn i hi
  have hi' : i < m ∧ i ∉ removed := by simpa [deletionPrefix] using hi
  simpa [deletionPrefix] using And.intro (hi'.1.trans_le hmn) hi'.2

theorem centralPrefixSum_mono (a : ℕ → ℕ) (removed : Finset ℕ) :
    Monotone (centralPrefixSum a removed) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset (deletionPrefix_mono removed hmn)

theorem centralPrefixRepresents_mono {a : ℕ → ℕ} {removed : Finset ℕ} {m n x : ℕ}
    (hmn : m ≤ n) (rep : centralPrefixRepresents a removed m x) :
    centralPrefixRepresents a removed n x := by
  obtain ⟨s, hs, hsum⟩ := rep
  exact ⟨s, hs.trans (deletionPrefix_mono removed hmn), hsum⟩

theorem centralPrefixRepresents_reflect {a : ℕ → ℕ} {removed : Finset ℕ} {n x : ℕ}
    (rep : centralPrefixRepresents a removed n x) :
    centralPrefixRepresents a removed n (centralPrefixSum a removed n - x) := by
  classical
  obtain ⟨s, hs, hsum⟩ := rep
  have split : (deletionPrefix removed n \ s).sum a + s.sum a =
      (deletionPrefix removed n).sum a := Finset.sum_sdiff (f := a) hs
  unfold centralPrefixSum
  refine ⟨deletionPrefix removed n \ s, Finset.sdiff_subset, ?_⟩
  omega

theorem centralPrefix_missing_below_cut {a : ℕ → ℕ} (monotone : Monotone a)
    {removed : Finset ℕ} {threshold n x : ℕ} (thresholdPos : 0 < threshold)
    (complete : ∀ y ≥ threshold, ∃ chosen : Finset ℕ,
      Disjoint chosen removed ∧ chosen.sum a = y)
    (lower : threshold ≤ x) (upper : x + threshold ≤ centralPrefixSum a removed n)
    (missing : ¬ centralPrefixRepresents a removed n x) :
    ∃ j < n, ∃ err < threshold, centralPrefixSum a removed j = x + err := by
  classical
  have ht : ∃ i, x + threshold ≤ centralPrefixSum a removed i := ⟨n, upper⟩
  let cut := Nat.find ht
  have cutH : x + threshold ≤ centralPrefixSum a removed cut := Nat.find_spec ht
  have cutLe : cut ≤ n := Nat.find_min' ht upper
  have cutPos : 0 < cut := by
    by_contra! hx
    have hz : cut = 0 := by omega
    simp [hz, centralPrefixSum, deletionPrefix] at cutH
    omega
  let j := cut - 1
  have jLt : j < cut := by dsimp [j]; omega
  have jSucc : j + 1 = cut := by dsimp [j]; omega
  have jUpper : centralPrefixSum a removed j < x + threshold :=
    Nat.lt_of_not_ge (Nat.find_min ht jLt)
  have stays : j ∉ removed := by
    intro jRemoved
    have same : centralPrefixSum a removed cut = centralPrefixSum a removed j := by
      rw [← jSucc, centralPrefixSum, deletionPrefix_succ_of_mem removed jRemoved]
      rfl
    omega
  have hjOut : j ∉ deletionPrefix removed j := by simp [deletionPrefix]
  have cutSum : centralPrefixSum a removed cut = a j + centralPrefixSum a removed j := by
    rw [← jSucc, centralPrefixSum, deletionPrefix_succ_of_notMem removed stays,
      Finset.sum_insert hjOut]
    rfl
  have jLower : x ≤ centralPrefixSum a removed j := by
    by_contra! small
    let y := centralPrefixSum a removed cut - x
    have yBounds : threshold ≤ y ∧ y < a j := by dsimp [y]; omega
    obtain ⟨s, avoids, hsum⟩ := complete y yBounds.1
    have early : s ⊆ deletionPrefix removed cut := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, Finset.disjoint_left.mp avoids hi⟩
      by_contra! hLate
      have term : a j ≤ a i := monotone (jLt.le.trans hLate)
      have termBound : a i ≤ s.sum a := by
        simpa using Finset.sum_le_sum_of_subset (f := a) (Finset.singleton_subset_iff.mpr hi)
      omega
    have reflected := centralPrefixRepresents_reflect (a := a) (x := y) ⟨s, early, hsum⟩
    have value : centralPrefixSum a removed cut - y = x := by dsimp [y]; omega
    rw [value] at reflected
    exact missing (centralPrefixRepresents_mono cutLe reflected)
  refine ⟨j, jLt.trans_le cutLe, centralPrefixSum a removed j - x, ?_, ?_⟩ <;> omega

def centralRepresents (a : ℕ → ℕ) (removed : Finset ℕ) (x : ℕ) : Prop :=
  ∃ chosen : Finset ℕ, Disjoint chosen removed ∧ chosen.sum a = x

theorem centralRepresents_iff_eventual_prefix {a : ℕ → ℕ} {removed : Finset ℕ} {x : ℕ} :
    centralRepresents a removed x ↔ ∃ n, centralPrefixRepresents a removed n x := by
  constructor
  · rintro ⟨chosen, avoids, total⟩
    refine ⟨chosen.sup id + 1, chosen, ?_, total⟩
    intro i hi
    have lower : i ≤ chosen.sup id := Finset.le_sup (f := id) hi
    simpa [deletionPrefix] using And.intro (Nat.lt_succ_of_le lower) (Finset.disjoint_left.mp avoids hi)
  · rintro ⟨n, chosen, bounded, total⟩
    exact ⟨chosen, (deletionPrefix_disjoint removed n).mono_left bounded, total⟩

theorem centralPrefix_uniform_below (a : ℕ → ℕ) (removed : Finset ℕ) (T : ℕ) :
    ∃ n, ∀ x < T, centralRepresents a removed x → centralPrefixRepresents a removed n x := by
  induction T with
  | zero => exact ⟨0, fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
  | succ T ih =>
    obtain ⟨n, h⟩ := ih
    by_cases ht : centralRepresents a removed T
    · obtain ⟨nT, rep⟩ := centralRepresents_iff_eventual_prefix.mp ht
      refine ⟨max n nT, ?_⟩
      intro x hx hxRep
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with lt | rfl
      · exact centralPrefixRepresents_mono (le_max_left _ _) (h x lt hxRep)
      · exact centralPrefixRepresents_mono (le_max_right _ _) rep
    · refine ⟨n, ?_⟩
      intro x hx hxRep
      have xBelow : x < T := by
        by_contra! hge
        have eq : x = T := by omega
        exact ht (eq ▸ hxRep)
      exact h x xBelow hxRep

theorem centralPrefix_missing_has_global_label {a : ℕ → ℕ} {removed : Finset ℕ}
    (monotone : Monotone a) {T N x J : ℕ} (pos : 0 < T)
    (complete : ∀ y ≥ T, centralRepresents a removed y)
    (lowRep : ∀ y < T, centralRepresents a removed y → centralPrefixRepresents a removed J y)
    (beyond : centralPrefixSum a removed J < x)
    (lower : T ≤ x) (upper : x + T ≤ centralPrefixSum a removed N)
    (missing : ¬ centralPrefixRepresents a removed N x) :
    ∃ j < N, J < j ∧ ∃ e < T, 0 < e ∧ ¬ centralRepresents a removed e ∧
      centralPrefixSum a removed j = x + e := by
  obtain ⟨j, before, e, hsmall, place⟩ :=
    centralPrefix_missing_below_cut monotone pos complete lower upper missing
  have jLater : J < j := by
    by_contra! early
    have := centralPrefixSum_mono a removed early
    omega
  have globalMissing : ¬ centralRepresents a removed e := by
    intro global
    have rep := centralPrefixRepresents_mono jLater.le (lowRep e hsmall global)
    have reflected := centralPrefixRepresents_reflect rep
    have value : centralPrefixSum a removed j - e = x := by omega
    rw [value] at reflected
    exact missing (centralPrefixRepresents_mono before.le reflected)
  have positive : 0 < e := by
    by_contra! zero
    have eq : e = 0 := by omega
    exact globalMissing ⟨∅, by simp, by simp [eq]⟩
  exact ⟨j, before, jLater, e, hsmall, positive, globalMissing, place⟩

private theorem centralPrefixSum_step (a : ℕ → ℕ) (j : ℕ) :
    centralPrefixSum a ∅ (j + 1) = a j + centralPrefixSum a ∅ j := by
  have absent : j ∉ deletionPrefix ∅ j := by simp [deletionPrefix]
  have keep : j ∉ (∅ : Finset ℕ) := by simp
  unfold centralPrefixSum
  rw [deletionPrefix_succ_of_notMem _ keep, Finset.sum_insert absent]

theorem centralPrefix_separated_cut_totals {a : ℕ → ℕ} (monotone : Monotone a)
    {J i j width : ℕ} (hi : J ≤ i) (ordered : i < j) (large : width < a J) :
    centralPrefixSum a ∅ i + width < centralPrefixSum a ∅ j := by
  have gap := large.trans_le (monotone hi)
  have later := centralPrefixSum_mono a ∅ (Nat.succ_le_of_lt ordered)
  rw [centralPrefixSum_step] at later
  omega

theorem centralPrefix_missing_family_shared_cut {a : ℕ → ℕ}
    (monotone : Monotone a) {T N J x₀ : ℕ} (pos : 0 < T)
    (complete : ∀ y ≥ T, centralRepresents a ∅ y)
    (lowRep : ∀ y < T, centralRepresents a ∅ y → centralPrefixRepresents a ∅ J y)
    (separated : 3 * T < a J) {family : Set ℕ} (anchor : x₀ ∈ family)
    (central : ∀ x ∈ family, centralPrefixSum a ∅ J < x ∧ T ≤ x ∧
      x + T ≤ centralPrefixSum a ∅ N ∧ ¬ centralPrefixRepresents a ∅ N x)
    (spread : ∀ x ∈ family, x ≤ x₀ + 2 * T ∧ x₀ ≤ x + 2 * T) :
    ∃ j < N, J < j ∧ ∀ x ∈ family, ∃ e < T,
      0 < e ∧ ¬ centralRepresents a ∅ e ∧ centralPrefixSum a ∅ j = x + e := by
  obtain ⟨x₀Large, x₀Lo, x₀Hi, x₀Miss⟩ := central x₀ anchor
  obtain ⟨j, jBefore, jLater, e₀, e₀Small, _, _, place₀⟩ :=
    centralPrefix_missing_has_global_label monotone pos complete lowRep x₀Large x₀Lo x₀Hi x₀Miss
  refine ⟨j, jBefore, jLater, ?_⟩
  intro x hx
  obtain ⟨xLarge, xLo, xHi, xMiss⟩ := central x hx
  obtain ⟨i, _, iLater, e, eSmall, ePos, eMissing, place⟩ :=
    centralPrefix_missing_has_global_label monotone pos complete lowRep xLarge xLo xHi xMiss
  obtain ⟨spreadAbove, spreadBelow⟩ := spread x hx
  have same : i = j := by
    rcases lt_trichotomy i j with earlier | equal | later
    · have gap := centralPrefix_separated_cut_totals monotone iLater.le earlier separated
      omega
    · exact equal
    · have gap := centralPrefix_separated_cut_totals monotone jLater.le later separated
      omega
  exact ⟨e, eSmall, ePos, eMissing, same ▸ place⟩

theorem no_unbounded_increasing_potential {σ : Type*} (cut potential : σ → ℕ)
    {bound : ℕ} (bounded : ∀ s, potential s ≤ bound)
    (transition : ∀ n, ∃ d, ∀ s, d ≤ cut s →
      ∃ t, n ≤ cut t ∧ potential s < potential t) :
    ∃ cutoff, ∀ s, cut s < cutoff := by
  have threshold : ∀ p, ∃ cutoff, ∀ s, cutoff ≤ cut s → potential s + p ≤ bound := by
    intro p
    induction p with
    | zero => exact ⟨0, fun s _ => by simpa using bounded s⟩
    | succ p ih =>
      obtain ⟨previous, previousBound⟩ := ih
      obtain ⟨cutoff, move⟩ := transition previous
      refine ⟨cutoff, ?_⟩
      intro s hs
      obtain ⟨t, tCut, tPotential⟩ := move s hs
      have tBound := previousBound t tCut
      omega
  obtain ⟨cutoff, hcutoff⟩ := threshold (bound + 1)
  refine ⟨cutoff, ?_⟩
  intro s
  by_contra! hs
  have h := hcutoff s hs
  omega

private theorem centralPrefixRepresents_add_term {a : ℕ → ℕ}
    {j k N x : ℕ} (hj : j ≤ k) (hk : k < N)
    (rep : centralPrefixRepresents a ∅ j x) :
    centralPrefixRepresents a ∅ N (x + a k) := by
  obtain ⟨s, hs, equal⟩ := rep
  have notIn : k ∉ s := by
    intro h
    have early : k < j := by simpa [deletionPrefix] using hs h
    omega
  have insertIn : insert k s ⊆ deletionPrefix ∅ N := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨by simpa [deletionPrefix] using hk, hs.trans (deletionPrefix_mono ∅ (hj.trans hk.le))⟩
  exact ⟨insert k s, insertIn, by rw [Finset.sum_insert notIn, equal, add_comm]⟩

structure MissingSumState (a : ℕ → ℕ) (T : ℕ) where
  cut : ℕ
  horizon : ℕ
  cut_before_horizon : cut < horizon
  labels : Finset ℕ
  labels_nonempty : labels.Nonempty
  labels_valid : ∀ e ∈ labels, 0 < e ∧ e < T ∧ ¬ centralRepresents a ∅ e
  labels_missing : ∀ e ∈ labels,
    ¬ centralPrefixRepresents a ∅ horizon (centralPrefixSum a ∅ cut - e)

theorem MissingSumState.first_larger_gap {a : ℕ → ℕ} (mono : Monotone a)
    {T : ℕ} (s : MissingSumState a T)
    (complete : ∀ y ≥ T, centralRepresents a ∅ y)
    (firstLarge : T ≤ a s.cut) {b : ℕ}
    (above : a s.cut < b) (step : ∀ i, a i ≤ a s.cut ∨ b ≤ a i)
    {e : ℕ} (member : e ∈ s.labels) :
    b - a s.cut ≤ e := by
  obtain ⟨ePos, eSmall, eMissing⟩ := s.labels_valid e member
  by_contra! tooFar
  obtain ⟨chosen, _, total⟩ := complete (a s.cut + e) (by omega)
  have everySmaller : ∀ i ∈ chosen, a i < a s.cut := by
    intro i hi
    have termLe : a i ≤ chosen.sum a := by
      simpa using Finset.sum_le_sum_of_subset (f := a) (Finset.singleton_subset_iff.mpr hi)
    rcases step i with lesser | greater
    · by_contra! atLeast
      have eq : a i = a s.cut := le_antisymm lesser atLeast
      have balance : (chosen.erase i).sum a + a i = chosen.sum a := Finset.sum_erase_add _ _ hi
      exact eMissing ⟨chosen.erase i, by simp, by omega⟩
    · omega
  have early : chosen ⊆ deletionPrefix ∅ s.cut := by
    intro i hi
    have smaller := everySmaller i hi
    have before : i < s.cut := by
      by_contra! later
      exact (Nat.not_lt_of_ge (mono later)) smaller
    simpa [deletionPrefix] using before
  have prefixBound : a s.cut + e ≤ centralPrefixSum a ∅ s.cut := by
    rw [← total]
    exact Finset.sum_le_sum_of_subset early
  have fromPrefix : centralPrefixRepresents a ∅ s.cut (a s.cut + e) :=
    ⟨chosen, early, total⟩
  have reflected := centralPrefixRepresents_reflect fromPrefix
  have extended := centralPrefixRepresents_add_term le_rfl s.cut_before_horizon reflected
  have output : centralPrefixSum a ∅ s.cut - (a s.cut + e) + a s.cut =
      centralPrefixSum a ∅ s.cut - e := by omega
  rw [output] at extended
  exact s.labels_missing e member extended

theorem MissingSumState.missing_after_subtracting {a : ℕ → ℕ} {T : ℕ}
    (s : MissingSumState a T) {e k : ℕ} (member : e ∈ s.labels)
    (available : s.cut ≤ k ∧ k < s.horizon)
    (room : a k + e ≤ centralPrefixSum a ∅ s.cut) :
    ¬ centralPrefixRepresents a ∅ s.cut (centralPrefixSum a ∅ s.cut - a k - e) := by
  intro rep
  have extended := centralPrefixRepresents_add_term available.1 available.2 rep
  have total : centralPrefixSum a ∅ s.cut - a k - e + a k =
      centralPrefixSum a ∅ s.cut - e := by omega
  rw [total] at extended
  exact s.labels_missing e member extended

theorem MissingSumState.of_missing_family {a : ℕ → ℕ} (mono : Monotone a)
    {T N J : ℕ} (pos : 0 < T)
    (complete : ∀ y ≥ T, centralRepresents a ∅ y)
    (lowRep : ∀ y < T, centralRepresents a ∅ y → centralPrefixRepresents a ∅ J y)
    (separated : 3 * T < a J)
    {family : Finset ℕ} (nonempty : family.Nonempty)
    (central : ∀ x ∈ family, centralPrefixSum a ∅ J < x ∧ T ≤ x ∧
      x + T ≤ centralPrefixSum a ∅ N ∧ ¬ centralPrefixRepresents a ∅ N x)
    (spread : ∀ x ∈ family, ∀ y ∈ family, x ≤ y + 2*T) :
    ∃ s : MissingSumState a T, s.horizon = N ∧ J < s.cut ∧
      s.labels.card = family.card ∧
      (∀ x ∈ family, centralPrefixSum a ∅ s.cut - x ∈ s.labels ∧
        x ≤ centralPrefixSum a ∅ s.cut) ∧
      (∀ e ∈ s.labels, ∃ x ∈ family, centralPrefixSum a ∅ s.cut = x + e) := by
  obtain ⟨anchor, anchorMem⟩ := nonempty
  obtain ⟨j, before, later, loc⟩ :=
    centralPrefix_missing_family_shared_cut mono pos complete lowRep separated
      (family := (family : Set ℕ)) (x₀ := anchor) anchorMem central
      (fun x hx => ⟨spread x hx anchor anchorMem, spread anchor anchorMem x hx⟩)
  let dist := fun x => centralPrefixSum a ∅ j - x
  let labels := family.image dist
  have xBound : ∀ x ∈ family, x ≤ centralPrefixSum a ∅ j := by
    intro x hx
    obtain ⟨e, _, _, _, place⟩ := loc x hx
    omega
  have distInj : Set.InjOn dist (family : Set ℕ) := by
    intro x hx y hy same
    change centralPrefixSum a ∅ j - x = centralPrefixSum a ∅ j - y at same
    have xle := xBound x hx
    have yle := xBound y hy
    omega
  have good : ∀ e ∈ labels, 0 < e ∧ e < T ∧ ¬ centralRepresents a ∅ e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨e, small, positive, missing, place⟩ := loc x hx
    have equal : dist x = e := by dsimp [dist]; omega
    simpa [equal] using And.intro positive (And.intro small missing)
  have missing : ∀ e ∈ labels,
      ¬ centralPrefixRepresents a ∅ N (centralPrefixSum a ∅ j - e) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    have equal : centralPrefixSum a ∅ j - dist x = x := by
      have := xBound x hx
      dsimp [dist]
      omega
    rw [equal]
    exact (central x hx).2.2.2
  let s : MissingSumState a T :=
    ⟨j, N, before, labels, ⟨dist anchor, Finset.mem_image_of_mem dist anchorMem⟩, good, missing⟩
  refine ⟨s, rfl, later, Finset.card_image_of_injOn distInj, ?_, ?_⟩
  · intro x hx
    exact ⟨Finset.mem_image_of_mem dist hx, xBound x hx⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    refine ⟨x, hx, ?_⟩
    have h := xBound x hx
    dsimp [s, dist]
    omega

theorem MissingSumState.first_larger {a : ℕ → ℕ} (mono : Monotone a)
    (unbounded : ∀ v, ∃ i, v ≤ a i) (j : ℕ) :
    ∃ k, j < k ∧ a j < a k ∧ (∀ i, a i ≤ a j ∨ a k ≤ a i) ∧
      ∀ i, j ≤ i → i < k → a i = a j := by
  classical
  have larger : ∃ i, a j < a i := by
    obtain ⟨i, hi⟩ := unbounded (a j + 1)
    exact ⟨i, by omega⟩
  let k := Nat.find larger
  have kBigger : a j < a k := Nat.find_spec larger
  have jBefore : j < k := by
    by_contra! h
    exact (Nat.not_lt_of_ge (mono h)) kBigger
  have values : ∀ i, i < k → a i ≤ a j :=
    fun i before => Nat.le_of_not_gt (Nat.find_min larger before)
  refine ⟨k, jBefore, kBigger, ?_, ?_⟩
  · intro i
    rcases lt_or_ge i k with before | after
    · exact Or.inl (values i before)
    · exact Or.inr (mono after)
  · exact fun i lo hi => le_antisymm (values i hi) (mono lo)

theorem MissingSumState.distinct_transition {a : ℕ → ℕ} (mono : Monotone a)
    {T J : ℕ} (s : MissingSumState a T)
    (Tpos : 0 < T) (complete : ∀ y ≥ T, centralRepresents a ∅ y)
    (lowRep : ∀ y < T, centralRepresents a ∅ y → centralPrefixRepresents a ∅ J y)
    (separated : 3 * T < a J) (firstLarge : T ≤ a s.cut)
    (slack : max (centralPrefixSum a ∅ J) T + 2*T <
      centralPrefixSum a ∅ s.cut - a s.cut)
    {k : ℕ} (kAfter : s.cut ≤ k) (kBefore : k < s.horizon)
    (larger : a s.cut < a k) (firstLarger : ∀ i, a i ≤ a s.cut ∨ a k ≤ a i) :
    ∃ t : MissingSumState a T, J < t.cut ∧ s.labels.card < t.labels.card := by
  classical
  let S := centralPrefixSum a ∅ s.cut
  let lowerImage := fun e => S - a s.cut - e
  let upperImage := fun e => S - a k - e
  let family := (s.labels.image lowerImage) ∪ (s.labels.image upperImage)
  have delta : a k - a s.cut < T := by
    obtain ⟨e, he⟩ := s.labels_nonempty
    exact (s.first_larger_gap mono complete firstLarge larger firstLarger he).trans_lt
      (s.labels_valid e he).2.1
  have inRange : ∀ x ∈ family, S - a s.cut - 2*T ≤ x ∧ x ≤ S - a s.cut ∧
      ¬ centralPrefixRepresents a ∅ s.cut x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have small := (s.labels_valid e he).2.1
      have room : a s.cut + e ≤ S := by dsimp [S] at *; omega
      refine ⟨?_, ?_, s.missing_after_subtracting he ⟨le_rfl, s.cut_before_horizon⟩ room⟩ <;>
        dsimp [lowerImage, S] at * <;> omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have small := (s.labels_valid e he).2.1
      have room : a k + e ≤ S := by dsimp [S] at *; omega
      refine ⟨?_, ?_, s.missing_after_subtracting he ⟨kAfter, kBefore⟩ room⟩ <;>
        dsimp [upperImage, S] at * <;> omega
  have familyNonempty : family.Nonempty := by
    obtain ⟨e, he⟩ := s.labels_nonempty
    exact ⟨lowerImage e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)⟩
  have central : ∀ x ∈ family, centralPrefixSum a ∅ J < x ∧ T ≤ x ∧
      x + T ≤ centralPrefixSum a ∅ s.cut ∧ ¬ centralPrefixRepresents a ∅ s.cut x := by
    intro x hx
    obtain ⟨lo, hi, missing⟩ := inRange x hx
    have jMax := le_max_left (centralPrefixSum a ∅ J) T
    have tMax := le_max_right (centralPrefixSum a ∅ J) T
    exact ⟨by dsimp [S] at *; omega, by dsimp [S] at *; omega,
      by dsimp [S] at *; omega, missing⟩
  have spread : ∀ x ∈ family, ∀ y ∈ family, x ≤ y + 2*T := by
    intro x hx y hy
    have high := (inRange x hx).2.1
    have low := (inRange y hy).1
    omega
  obtain ⟨t, _, later, card_eq, _⟩ :=
    MissingSumState.of_missing_family mono Tpos complete lowRep separated familyNonempty central spread
  have inj : Set.InjOn lowerImage (s.labels : Set ℕ) := by
    intro e he e' he' same
    have small := (s.labels_valid e he).2.1
    have small' := (s.labels_valid e' he').2.1
    dsimp [lowerImage, S] at same
    omega
  have strict : s.labels.image lowerImage ⊂ family := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left, ?_⟩
    intro equal
    let largest := s.labels.max' s.labels_nonempty
    have largestMem : largest ∈ s.labels := Finset.max'_mem _ _
    have member : upperImage largest ∈ family :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ largestMem)
    rw [← equal] at member
    obtain ⟨e, he, hvalue⟩ := Finset.mem_image.mp member
    have largestGe : e ≤ largest := Finset.le_max' _ _ he
    have largestSmall := (s.labels_valid largest largestMem).2.1
    dsimp [lowerImage, upperImage, S] at hvalue
    omega
  refine ⟨t, later, ?_⟩
  rw [card_eq, ← Finset.card_image_of_injOn inj]
  exact Finset.card_lt_card strict

private theorem centralPrefixSum_constant_segment (a : ℕ → ℕ) {i j v : ℕ}
    (ordered : i ≤ j) (terms : ∀ k, i ≤ k → k < j → a k = v) :
    centralPrefixSum a ∅ j = centralPrefixSum a ∅ i + (j - i) * v := by
  induction j, ordered using Nat.le_induction with
  | base => simp
  | succ j ordered ih =>
    have top := terms j ordered (Nat.lt_succ_self _)
    have earlier : ∀ k, i ≤ k → k < j → a k = v :=
      fun k lo hi => terms k lo (hi.trans (Nat.lt_succ_self _))
    rw [centralPrefixSum_step, top, ih earlier, Nat.succ_sub ordered, Nat.succ_mul]
    omega

private theorem centralPrefixRepresents_add_constant_segment {a : ℕ → ℕ} {i j v x : ℕ}
    (ordered : i ≤ j) (terms : ∀ k, i ≤ k → k < j → a k = v)
    (rep : centralPrefixRepresents a ∅ i x) :
    centralPrefixRepresents a ∅ j (x + (j - i) * v) := by
  induction j, ordered using Nat.le_induction with
  | base => simpa using rep
  | succ j ordered ih =>
    have top := terms j ordered (Nat.lt_succ_self _)
    have earlier : ∀ k, i ≤ k → k < j → a k = v :=
      fun k lo hi => terms k lo (hi.trans (Nat.lt_succ_self _))
    have appended := centralPrefixRepresents_add_term (k := j)
      le_rfl (Nat.lt_succ_self _) (ih earlier)
    rw [top] at appended
    rw [Nat.succ_sub ordered, Nat.succ_mul, ← add_assoc]
    exact appended

def MissingSumState.isDistinct {a : ℕ → ℕ} {T : ℕ} (s : MissingSumState a T) : Prop :=
  ∃ k, s.cut ≤ k ∧ k < s.horizon ∧ a s.cut < a k

def MissingSumState.isNormalized {a : ℕ → ℕ} {T : ℕ} (s : MissingSumState a T) : Prop :=
  s.isDistinct ∨ s.cut = 0 ∨ a (s.cut - 1) < a s.cut

theorem MissingSumState.normalize {a : ℕ → ℕ} (mono : Monotone a)
    {T floor : ℕ} (s : MissingSumState a T)
    (later : floor < s.cut) (afterFloorBlock : a floor < a s.cut)
    (floorSum : T ≤ centralPrefixSum a ∅ floor) :
    ∃ t : MissingSumState a T, floor < t.cut ∧ t.labels = s.labels ∧
      t.isNormalized ∧ (t.isDistinct ↔ s.isDistinct) := by
  classical
  by_cases distinct : s.isDistinct
  · exact ⟨s, later, rfl, Or.inl distinct, Iff.rfl⟩
  have same : ∃ i, a i = a s.cut := ⟨s.cut, rfl⟩
  let i := Nat.find same
  have iVal : a i = a s.cut := Nat.find_spec same
  have iLe : i ≤ s.cut := Nat.find_min' same rfl
  have trulyLate : floor < i := by
    by_contra! hi
    have cmp := mono hi
    omega
  have previous : a (i-1) < a i := by
    have ipos : 0 < i := by omega
    have different := Nat.find_min same (m := i-1) (by omega : i-1 < i)
    have le := mono (show i - 1 ≤ i by omega)
    omega
  have segment : ∀ k, i ≤ k → k < s.cut + 1 → a k = a i := by
    intro k lo hi
    exact le_antisymm ((mono (Nat.le_of_lt_succ hi)).trans_eq iVal.symm) (mono lo)
  have total : centralPrefixSum a ∅ s.cut =
      centralPrefixSum a ∅ i + (s.cut-i) * a i :=
    centralPrefixSum_constant_segment a iLe (fun k lo hi => segment k lo (by omega))
  have lateSum : T ≤ centralPrefixSum a ∅ i :=
    floorSum.trans (centralPrefixSum_mono a ∅ trulyLate.le)
  have missing : ∀ e ∈ s.labels,
      ¬ centralPrefixRepresents a ∅ (i+1) (centralPrefixSum a ∅ i - e) := by
    intro e he rep
    have eSmall := (s.labels_valid e he).2.1
    have endLe : i+1 ≤ s.cut+1 := by omega
    have extended := centralPrefixRepresents_add_constant_segment endLe
      (fun k lo hi => segment k (by omega) hi) rep
    have indexDiff : s.cut + 1 - (i + 1) = s.cut - i := by omega
    rw [indexDiff] at extended
    have termSum : centralPrefixSum a ∅ i - e + (s.cut-i) * a i =
        centralPrefixSum a ∅ s.cut - e := by omega
    rw [termSum] at extended
    exact s.labels_missing e he (centralPrefixRepresents_mono s.cut_before_horizon extended)
  let t : MissingSumState a T :=
    ⟨i, i+1, Nat.lt_succ_self _, s.labels, s.labels_nonempty, s.labels_valid, missing⟩
  have tConstant : ¬ t.isDistinct := by
    rintro ⟨k, lo, hi, larger⟩
    change i ≤ k at lo
    change k < i+1 at hi
    change a i < a k at larger
    have eq : k = i := by omega
    simp [eq] at larger
  exact ⟨t, trulyLate, rfl, Or.inr (Or.inr previous), iff_of_false tConstant distinct⟩

theorem MissingSumState.constant_transition {a : ℕ → ℕ} (mono : Monotone a)
    {T J : ℕ} (s : MissingSumState a T)
    (Tpos : 0 < T) (complete : ∀ y ≥ T, centralRepresents a ∅ y)
    (lowRep : ∀ y < T, centralRepresents a ∅ y → centralPrefixRepresents a ∅ J y)
    (separated : 3 * T < a J) (firstLarge : T ≤ a s.cut)
    (previousSmaller : a (s.cut - 1) < a s.cut)
    (slack : max (centralPrefixSum a ∅ J) T + 2*T <
      centralPrefixSum a ∅ s.cut - a s.cut) :
    ∃ t : MissingSumState a T, J < t.cut ∧ t.labels.card = s.labels.card ∧
      (t.isDistinct ∨ s.labels.min' s.labels_nonempty < t.labels.min' t.labels_nonempty) := by
  classical
  let S := centralPrefixSum a ∅ s.cut
  let subtract := fun e => S - a s.cut - e
  let family := s.labels.image subtract
  have inRange : ∀ x ∈ family, S - a s.cut - T ≤ x ∧ x ≤ S - a s.cut ∧
      ¬ centralPrefixRepresents a ∅ s.cut x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have small := (s.labels_valid e he).2.1
    have room : a s.cut + e ≤ S := by dsimp [S] at *; omega
    refine ⟨?_, ?_, s.missing_after_subtracting he ⟨le_rfl, s.cut_before_horizon⟩ room⟩ <;>
      dsimp [subtract] <;> omega
  have central : ∀ x ∈ family, centralPrefixSum a ∅ J < x ∧ T ≤ x ∧
      x + T ≤ centralPrefixSum a ∅ s.cut ∧ ¬ centralPrefixRepresents a ∅ s.cut x := by
    intro x hx
    obtain ⟨lo, hi, missing⟩ := inRange x hx
    have jMax := le_max_left (centralPrefixSum a ∅ J) T
    have tMax := le_max_right (centralPrefixSum a ∅ J) T
    exact ⟨by dsimp [S] at *; omega, by dsimp [S] at *; omega,
      by dsimp [S] at *; omega, missing⟩
  have spread : ∀ x ∈ family, ∀ y ∈ family, x ≤ y + 2*T := by
    intro x hx y hy
    have high := (inRange x hx).2.1
    have low := (inRange y hy).1
    omega
  obtain ⟨t, tHorizon, later, cardEq, locate, fromFamily⟩ :=
    MissingSumState.of_missing_family mono Tpos complete lowRep separated
      (s.labels_nonempty.image _) central spread
  have inj : Set.InjOn subtract (s.labels : Set ℕ) := by
    intro e he f hf eq
    have eSmall := (s.labels_valid e he).2.1
    have fSmall := (s.labels_valid f hf).2.1
    dsimp [subtract, S] at eq
    omega
  refine ⟨t, later, cardEq.trans (Finset.card_image_of_injOn inj), ?_⟩
  by_cases distinct : t.isDistinct
  · exact Or.inl distinct
  right
  have before : t.cut < s.cut := by rw [← tHorizon]; exact t.cut_before_horizon
  let b := a t.cut
  have bLarge : 3*T < b := separated.trans_le (mono later.le)
  have same : ∀ i, t.cut ≤ i → i < s.cut → a i = b := by
    intro i lo hi
    apply le_antisymm _ (mono lo)
    by_contra! larger
    exact distinct ⟨i, lo, tHorizon.symm ▸ hi, larger⟩
  have bPrevious : a (s.cut - 1) = b :=
    same (s.cut-1) (by omega) (by omega)
  have larger : b < a s.cut := bPrevious ▸ previousSmaller
  have firstLarger : ∀ i, a i ≤ b ∨ a s.cut ≤ a i := by
    intro i
    by_cases lo : i < s.cut
    · exact Or.inl ((mono (show i ≤ s.cut - 1 by omega)).trans_eq bPrevious)
    · exact Or.inr (mono (Nat.le_of_not_gt lo))
  let copies := s.cut - t.cut
  have copiesPos : 0 < copies := by dsimp [copies]; omega
  have sumShift : S = centralPrefixSum a ∅ t.cut + copies * b :=
    centralPrefixSum_constant_segment a before.le same
  let e := s.labels.min' s.labels_nonempty
  have eMem : e ∈ s.labels := Finset.min'_mem _ _
  have eSmall := (s.labels_valid e eMem).2.1
  have shifted := locate (subtract e) (Finset.mem_image_of_mem _ eMem)
  let shiftedLabel := centralPrefixSum a ∅ t.cut - subtract e
  have shiftedMem : shiftedLabel ∈ t.labels := shifted.1
  have gap := t.first_larger_gap mono complete (by dsimp [b] at bLarge; omega)
    larger firstLarger shiftedMem
  have shiftedEq : shiftedLabel + copies * b = a s.cut + e := by
    have shiftedLe := shifted.2
    dsimp [shiftedLabel, subtract] at shiftedLe ⊢
    omega
  have copiesOne : copies = 1 := by
    by_contra! notOne
    have multiple : 2*b ≤ copies*b := Nat.mul_le_mul_right b (by omega)
    omega
  rw [copiesOne, one_mul] at sumShift
  let f := t.labels.min' t.labels_nonempty
  have fMem : f ∈ t.labels := Finset.min'_mem _ _
  obtain ⟨x, hx, fx⟩ := fromFamily f fMem
  obtain ⟨old, oldMem, rfl⟩ := Finset.mem_image.mp hx
  have oldSmall := (s.labels_valid old oldMem).2.1
  have least : e ≤ old := Finset.min'_le _ _ oldMem
  dsimp [subtract] at fx
  omega

noncomputable def MissingSumState.potential {a : ℕ → ℕ} {T : ℕ} (s : MissingSumState a T) : ℕ := by
  classical
  exact if s.isDistinct then (T+1) * (s.labels.card+1)
    else (T+1) * s.labels.card + s.labels.min' s.labels_nonempty

private theorem MissingSumState.potential_bounds {a : ℕ → ℕ} {T : ℕ} (s : MissingSumState a T) :
    (T+1) * s.labels.card + 1 ≤ s.potential ∧ s.potential ≤ (T+1) * (s.labels.card+1) := by
  classical
  have minMem : s.labels.min' s.labels_nonempty ∈ s.labels := Finset.min'_mem _ _
  obtain ⟨pos, small, _⟩ := s.labels_valid _ minMem
  unfold MissingSumState.potential
  split <;> rw [Nat.mul_succ] <;> omega

private theorem MissingSumState.potential_upper {a : ℕ → ℕ} {T : ℕ} (s : MissingSumState a T) :
    s.potential ≤ (T+1) * (T+1) := by
  have subset : s.labels ⊆ Finset.range T := by
    intro e he
    exact Finset.mem_range.mpr (s.labels_valid _ he).2.1
  have cardBound := Finset.card_le_card subset
  rw [Finset.card_range] at cardBound
  exact s.potential_bounds.2.trans (Nat.mul_le_mul_left _ (by omega))

private theorem MissingSumState.potential_mono_of_card_lt {a : ℕ → ℕ} {T : ℕ}
    {s t : MissingSumState a T} (cards : s.labels.card < t.labels.card) :
    s.potential < t.potential := by
  have le := Nat.mul_le_mul_left (T+1) (Nat.succ_le_of_lt cards)
  change (T+1) * (s.labels.card+1) ≤ (T+1) * t.labels.card at le
  have sb := s.potential_bounds.2
  have tb := t.potential_bounds.1
  omega

private theorem MissingSumState.potential_eq_of_labels_type {a : ℕ → ℕ} {T : ℕ}
    {s t : MissingSumState a T} (labelsEq : t.labels = s.labels)
    (typeEq : t.isDistinct ↔ s.isDistinct) :
    t.potential = s.potential := by
  classical
  have minEq : t.labels.min' t.labels_nonempty = s.labels.min' s.labels_nonempty := by
    apply le_antisymm
    · apply Finset.min'_le
      rw [labelsEq]
      exact Finset.min'_mem _ _
    · apply Finset.min'_le
      rw [← labelsEq]
      exact Finset.min'_mem _ _
  unfold MissingSumState.potential
  rw [typeEq, minEq, congrArg Finset.card labelsEq]

theorem centralPrefix_unbounded_central_interval {a : ℕ → ℕ} (mono : Monotone a)
    (unbounded : ∀ v, ∃ i, v ≤ a i) {T : ℕ} (pos : 0 < T)
    (complete : ∀ y ≥ T, centralRepresents a ∅ y)
    (slack : ∀ c, ∃ n, ∀ j ≥ n, a j + c ≤ centralPrefixSum a ∅ j) :
    ∃ cutoff, ∀ N ≥ cutoff, ∀ x, T ≤ x → x+T ≤ centralPrefixSum a ∅ N →
      centralPrefixRepresents a ∅ N x := by
  classical
  obtain ⟨lowCut, lowRep⟩ := centralPrefix_uniform_below a ∅ T
  obtain ⟨sumCut, sumTerms⟩ := unbounded T
  have sumAt : T ≤ centralPrefixSum a ∅ (sumCut + 1) := by
    rw [centralPrefixSum_step]
    omega
  let Normalized := {s : MissingSumState a T // s.isNormalized}
  have laterCut : ∀ floor, ∃ J, floor < J ∧ lowCut ≤ J ∧
      3*T < a J ∧ a floor < a J := by
    intro floor
    obtain ⟨i, large⟩ := unbounded (max (3*T) (a floor) + 1)
    let J := max (max floor lowCut) i + 1
    have fi : floor ≤ max (max floor lowCut) i :=
      (le_max_left floor lowCut).trans (le_max_left _ _)
    have li : lowCut ≤ max (max floor lowCut) i :=
      (le_max_right floor lowCut).trans (le_max_left _ _)
    have ii : i ≤ max (max floor lowCut) i := le_max_right _ _
    have val := mono (show i ≤ J by dsimp [J]; omega)
    exact ⟨J, by dsimp [J]; omega, by dsimp [J]; omega, by omega, by omega⟩
  have step : ∀ n, ∃ d, ∀ s : Normalized, d ≤ s.val.cut →
      ∃ t : Normalized, n ≤ t.val.cut ∧ s.val.potential < t.val.potential := by
    intro n
    let floor := max n (sumCut+1)
    have aboveN : n ≤ floor := le_max_left _ _
    have sumFloor : T ≤ centralPrefixSum a ∅ floor :=
      sumAt.trans (centralPrefixSum_mono a ∅ (le_max_right _ _))
    obtain ⟨J, Jafter, Jlow, big, increase⟩ := laterCut floor
    have low : ∀ y < T, centralRepresents a ∅ y → centralPrefixRepresents a ∅ J y :=
      fun y hy hyRep => centralPrefixRepresents_mono Jlow (lowRep y hy hyRep)
    obtain ⟨d, dSlack⟩ := slack (max (centralPrefixSum a ∅ J) T + 2*T + 1)
    refine ⟨max (J+1) d, ?_⟩
    rintro ⟨s, norm⟩ hs
    change max (J+1) d ≤ s.cut at hs
    have Jbefore : J < s.cut := by have := le_max_left (J+1) d; omega
    have sLarge : T ≤ a s.cut := by
      have := mono Jbefore.le
      omega
    have sSlack : max (centralPrefixSum a ∅ J) T + 2*T <
        centralPrefixSum a ∅ s.cut - a s.cut := by
      have := dSlack s.cut ((le_max_right _ _).trans hs)
      omega
    have move : ∃ t : MissingSumState a T, J < t.cut ∧ s.potential < t.potential := by
      by_cases distinct : s.isDistinct
      · obtain ⟨k, kLater, large, first, constantBlock⟩ :=
          MissingSumState.first_larger mono unbounded s.cut
        obtain ⟨l, lLo, lHi, lBigger⟩ := distinct
        have kLe : k ≤ l := by
          by_contra! smaller
          exact (Nat.ne_of_gt lBigger) (constantBlock l lLo smaller)
        obtain ⟨t, tCut, cards⟩ := s.distinct_transition mono pos complete low big sLarge sSlack
          kLater.le (kLe.trans_lt lHi) large first
        exact ⟨t, tCut, MissingSumState.potential_mono_of_card_lt cards⟩
      · have prev : a (s.cut - 1) < a s.cut :=
          (norm.resolve_left distinct).resolve_left (by omega)
        obtain ⟨t, tCut, cards, outcome⟩ :=
          s.constant_transition mono pos complete low big sLarge prev sSlack
        refine ⟨t, tCut, ?_⟩
        unfold MissingSumState.potential
        rw [ite_eq_right distinct, cards]
        rcases outcome with tDistinct | grew
        · rw [ite_eq_left tDistinct, Nat.mul_succ]
          have minMem := Finset.min'_mem s.labels s.labels_nonempty
          have small := (s.labels_valid _ minMem).2.1
          omega
        · by_cases td : t.isDistinct
          · rw [ite_eq_left td, Nat.mul_succ]
            have minMem := Finset.min'_mem s.labels s.labels_nonempty
            have small := (s.labels_valid _ minMem).2.1
            omega
          · rw [ite_eq_right td]
            omega
    obtain ⟨t, tCut, score⟩ := move
    obtain ⟨next, nextCut, labelsEq, normal, typeEq⟩ :=
      t.normalize mono (Jafter.trans tCut) (increase.trans_le (mono tCut.le)) sumFloor
    exact ⟨⟨next, normal⟩, aboveN.trans nextCut.le,
      score.trans_eq (MissingSumState.potential_eq_of_labels_type labelsEq typeEq).symm⟩
  obtain ⟨stateBound, boundedStates⟩ :=
    no_unbounded_increasing_potential (fun s : Normalized => s.val.cut)
      (fun s => s.val.potential) (fun s => s.val.potential_upper) step
  let floor := max stateBound (sumCut+1)
  have floorBound : stateBound ≤ floor := le_max_left _ _
  have sumFloor : T ≤ centralPrefixSum a ∅ floor :=
    sumAt.trans (centralPrefixSum_mono a ∅ (le_max_right _ _))
  obtain ⟨J, Jafter, Jlow, _, increase⟩ := laterCut floor
  obtain ⟨cutoff, after⟩ := unbounded (centralPrefixSum a ∅ J + 1)
  refine ⟨cutoff, fun N hN x lower upper => ?_⟩
  by_contra missing
  obtain ⟨rep, _, total⟩ := complete x lower
  have lateTerm : ∃ i ∈ rep, N ≤ i := by
    by_contra! none
    apply missing
    exact ⟨rep, fun i hi => by simpa [deletionPrefix] using none i hi, total⟩
  obtain ⟨i, hi, later⟩ := lateTerm
  have le : a i ≤ x := by
    rw [← total]
    simpa using Finset.sum_le_sum_of_subset (f := a) (Finset.singleton_subset_iff.mpr hi)
  have xLarge : centralPrefixSum a ∅ J < x := by
    have h := mono (hN.trans later)
    omega
  obtain ⟨j, before, jAfter, e, small, positive, globalMissing, placement⟩ :=
    centralPrefix_missing_has_global_label mono pos complete
      (fun y hy h => centralPrefixRepresents_mono Jlow (lowRep y hy h))
      xLarge lower upper missing
  let s : MissingSumState a T := ⟨j, N, before, {e}, ⟨e, by simp⟩,
    fun f hf => by
      have equ : f = e := Finset.mem_singleton.mp hf
      rw [equ]
      exact ⟨positive, small, globalMissing⟩,
    fun f hf => by
      have h : f = e := Finset.mem_singleton.mp hf
      have hx : centralPrefixSum a ∅ j - f = x := by omega
      exact hx.symm ▸ missing⟩
  obtain ⟨t, tCut, _, normal, _⟩ :=
    s.normalize mono (Jafter.trans jAfter) (increase.trans_le (mono jAfter.le)) sumFloor
  exact (Nat.not_lt_of_ge (floorBound.trans tCut.le)) (boundedStates ⟨t, normal⟩)
