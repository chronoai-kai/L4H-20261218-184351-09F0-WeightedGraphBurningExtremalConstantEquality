import Legalization

namespace YuWeightedBurning

/-- Place centers with one round of propagation before the direct ignitions. -/
theorem burningNumber_le_two_phases {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {w : V → ℕ} {W : ℕ} (delays : ∀ v, w v ≤ W)
    (early late : List V) (hEarly : early.length ≤ W) (hLate : late.length ≤ W)
    (covers : ∀ v, (∃ u ∈ early, u = v ∨ G.Adj u v) ∨ v ∈ late) :
    burningNumber G w hG ≤ 2 * W := by
  let S : Calendar V := fun t =>
    if t < W then early[t]? else late[t - W]?
  apply (burningNumber_isLeast G w hG).2
  apply (completes_iff_legal_completes G w (2 * W)).mp
  refine ⟨S, ?_⟩
  intro v
  rcases covers v with ⟨u, hu, equal | edge⟩ | hv
  · subst v
    obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hu
    have before : i < W := hi.trans_le hEarly
    exact .source (show S i = some u by simp [S, before, hi, hval]) (by omega)
  · obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hu
    have before : i < W := hi.trans_le hEarly
    have source : ActiveBy G w S (i + 1) u :=
      .source (show S i = some u by simp [S, before, hi, hval]) le_rfl
    exact .transmit source edge (by have := delays u; omega)
  · obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hv
    have before : i < W := hi.trans_le hLate
    have phase : ¬ W + i < W := by omega
    exact .source (show S (W + i) = some v by simp [S, phase, hi, hval]) (by omega)

/-- A packing of W vertex-disjoint paths on three vertices suffices at order 4W. -/
theorem burningNumber_le_two_phases_of_triple_packing {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {w : V → ℕ} {W : ℕ}
    (delays : ∀ v, w v ≤ W) (hOrder : Fintype.card V ≤ 4 * W)
    (point : Fin W × Fin 3 ↪ V)
    (firstEdge : ∀ i, G.Adj (point (i, 1)) (point (i, 0)))
    (lastEdge : ∀ i, G.Adj (point (i, 1)) (point (i, 2))) :
    burningNumber G w hG ≤ 2 * W := by
  classical
  let used : Finset V := Finset.univ.map point
  let late := Finset.univ \ used
  let early := List.ofFn (fun i : Fin W => point (i, 1))
  have hUsed : used.card = 3 * W := by
    simp [used, Fintype.card_prod, Nat.mul_comm]
  have hLate : late.card ≤ W := by
    rw [show late.card = Fintype.card V - used.card by
      simpa [late] using Finset.card_sdiff_of_subset (Finset.subset_univ used)]
    omega
  apply burningNumber_le_two_phases hG delays early late.toList (by simp [early]) (by simpa using hLate)
  intro v
  by_cases member : v ∈ used
  · obtain ⟨⟨i, position⟩, _, rfl⟩ := Finset.mem_map.mp member
    left
    refine ⟨point (i, 1), ?_, ?_⟩
    · exact List.mem_ofFn.mpr ⟨i, rfl⟩
    · fin_cases position
      · exact Or.inr (firstEdge i)
      · exact Or.inl rfl
      · exact Or.inr (lastEdge i)
  · exact Or.inr (by simp [late, member])

open scoped BigOperators

/-- Join the last vertex of one path to the middle of a triple using the two
last vertices of a second path. The remaining complete triples stay on their paths. -/
theorem burningNumber_le_two_phases_of_joined_path_ends {V ι : Type} [Fintype V]
    [Fintype ι] {G : SimpleGraph V} (hG : G.Connected) {w : V → ℕ} {W : ℕ}
    (delays : ∀ v, w v ≤ W) (hOrder : Fintype.card V ≤ 4 * W)
    (blocks : ι → ℕ) (f : ι → ℕ → V)
    (hTotal : (∑ i, (3 * blocks i + 2)) = 4 * W)
    (hParts : 2 * Fintype.card ι = W + 3)
    (distinct : ∀ {i j m n}, m < 3 * blocks i + 2 → n < 3 * blocks j + 2 →
      f i m = f j n → (i, m) = (j, n))
    (step : ∀ i n, n + 1 < 3 * blocks i + 2 → G.Adj (f i n) (f i (n + 1)))
    {i j : ι} (different : i ≠ j)
    (bridge : G.Adj (f j (3 * blocks j)) (f i (3 * blocks i + 1))) :
    burningNumber G w hG ≤ 2 * W := by
  classical
  let Full := Σ k, Fin (blocks k)
  let Slot := Full ⊕ Unit
  have count : Fintype.card Slot = W := by
    simp only [Slot, Full, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
      Fintype.card_unit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hTotal
    simp at hTotal
    omega
  let positions (slot : Slot) (offset : Fin 3) : ι × ℕ :=
    match slot with
    | .inl ⟨k, b⟩ => (k, 3 * b.val + offset.val)
    | .inr _ =>
      if offset = 0 then (i, 3 * blocks i + 1)
      else (j, 3 * blocks j + (offset.val - 1))
  have within (slot : Slot) (offset : Fin 3) :
      (positions slot offset).2 < 3 * blocks (positions slot offset).1 + 2 := by
    cases slot with
    | inl full =>
      have valid := full.2.isLt
      have small := offset.isLt
      change 3 * full.2.val + offset.val < 3 * blocks full.1 + 2
      omega
    | inr special =>
      fin_cases offset <;> simp [positions]
  have noOverlap (left right : Slot × Fin 3)
      (same : positions left.1 left.2 = positions right.1 right.2) : left = right := by
    rcases left with ⟨left, x⟩
    rcases right with ⟨right, y⟩
    cases left with
    | inl l =>
      rcases l with ⟨k, b⟩
      cases right with
      | inl r =>
        rcases r with ⟨k', b'⟩
        have eqPart : k = k' := congrArg Prod.fst same
        subst k'
        have eqNat : 3 * b.val + x.val = 3 * b'.val + y.val := congrArg Prod.snd same
        have hx := x.isLt
        have hy := y.isLt
        have eqBlock : b = b' := Fin.ext (by omega)
        have eqOffset : x = y := Fin.ext (by omega)
        subst b'
        subst y
        rfl
      | inr r =>
        have bx := b.isLt
        have hx := x.isLt
        fin_cases y <;> simp [positions] at same <;> obtain ⟨rfl, equality⟩ := same <;> omega
    | inr l =>
      cases right with
      | inl r =>
        rcases r with ⟨k, b⟩
        have by' := b.isLt
        have hy := y.isLt
        fin_cases x <;> simp [positions] at same <;> obtain ⟨rfl, equality⟩ := same <;> omega
      | inr r =>
        cases l
        cases r
        fin_cases x <;> fin_cases y <;>
          first | rfl | simp [positions, different, Ne.symm different] at same
  let index := (Fintype.equivFinOfCardEq count).symm
  let point : Fin W × Fin 3 ↪ V :=
    ⟨fun pair =>
      let p := positions (index pair.1) pair.2
      f p.1 p.2, by
      intro left right same
      have eqPos := distinct (within (index left.1) left.2) (within (index right.1) right.2) same
      have eqPair := noOverlap (index left.1, left.2) (index right.1, right.2) eqPos
      have sameOffset : left.2 = right.2 :=
        congrArg (fun p : Slot × Fin 3 => p.2) eqPair
      exact Prod.ext (index.injective (congrArg Prod.fst eqPair)) sameOffset⟩
  apply burningNumber_le_two_phases_of_triple_packing hG delays hOrder point
  · intro t
    change G.Adj
      (f (positions (index t) 1).1 (positions (index t) 1).2)
      (f (positions (index t) 0).1 (positions (index t) 0).2)
    cases h : index t with
    | inl k =>
      rcases k with ⟨k, b⟩
      have valid := b.isLt
      simpa [positions] using (step k (3 * b.val) (by omega)).symm
    | inr special => simpa [positions] using bridge
  · intro t
    change G.Adj
      (f (positions (index t) 1).1 (positions (index t) 1).2)
      (f (positions (index t) 2).1 (positions (index t) 2).2)
    cases h : index t with
    | inl k =>
      rcases k with ⟨k, b⟩
      have valid := b.isLt
      simpa [positions] using step k (3 * b.val + 1) (by omega)
    | inr special => simpa [positions] using step j (3 * blocks j) (by omega)


end YuWeightedBurning
