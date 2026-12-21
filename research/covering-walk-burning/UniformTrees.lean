import Legalization

namespace YuWeightedBurning

private theorem transport_active {V : Type} {H G : SimpleGraph V} {u w : V → ℕ}
    (hHG : H ≤ G) (hwu : ∀ v, w v ≤ u v) {S : Calendar V} {r : ℕ} {v : V}
    (h : ActiveBy H u S r v) : ActiveBy G w S r v := by
  induction h with
  | source hs ht => exact .source hs ht
  | transmit _ e ht ih =>
    exact .transmit ih (hHG e) ((Nat.add_le_add_left (hwu _) _).trans ht)

theorem burningNumber_le_of_edges_and_delays {V : Type} [Fintype V]
    {H G : SimpleGraph V} (hH : H.Connected) (hG : G.Connected)
    (hHG : H ≤ G) {u w : V → ℕ} (hwu : ∀ v, w v ≤ u v) :
    burningNumber G w hG ≤ burningNumber H u hH := by
  obtain ⟨S, _, hS⟩ := (burningNumber_isLeast H u hH).1
  have hComplete : Completes G w S (burningNumber H u hH) :=
    fun v => transport_active hHG hwu (hS v)
  have hLegal := (completes_iff_legal_completes G w (burningNumber H u hH)).1 ⟨S, hComplete⟩
  exact (burningNumber_isLeast G w hG).2 hLegal

theorem maximumDelay_const_of_nonempty {V : Type} [Fintype V] [Nonempty V] (W : ℕ) :
    maximumDelay (fun _ : V => W) = W := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    (Finset.le_sup (f := fun _ : V => W) (Finset.mem_univ v))

/-- Replacing a connected graph by a spanning tree and every delay by the
original maximum preserves both parameters and can only increase the ratio. -/
theorem uniform_spanning_tree_dominates {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (w : V → ℕ) :
    ∃ (T : SimpleGraph V) (hT : T.IsTree), T ≤ G ∧
      burningRatio G w hG ≤ burningRatio T (fun _ => maximumDelay w) hT.connected := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have _ := hG.nonempty
  refine ⟨T, hT, hTG, ?_⟩
  have hle := burningNumber_le_of_edges_and_delays hT.connected hG hTG
    (fun v => Finset.le_sup (f := w) (Finset.mem_univ v))
  unfold burningRatio
  rw [maximumDelay_const_of_nonempty]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Real.sqrt_nonneg _)

/-- The joint limsup restricted to finite trees with a positive constant delay. -/
def IsUniformTreeJointLimsup (c : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (W : ℕ),
      0 < W → M ≤ Fintype.card V → M ≤ W →
      burningRatio T (fun _ => W) hT.connected ≤ c + ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ (V : Type) (finite : Fintype V),
    letI := finite
    ∃ (T : SimpleGraph V) (hT : T.IsTree) (W : ℕ),
      0 < W ∧ M ≤ Fintype.card V ∧ M ≤ W ∧
      c - ε < burningRatio T (fun _ => W) hT.connected)

theorem isJointLimsup_iff_uniform_trees (c : ℝ) :
    IsJointLimsup c ↔ IsUniformTreeJointLimsup c := by
  constructor
  · intro ⟨upper, lower⟩
    constructor
    · intro ε hε
      obtain ⟨M, hM⟩ := upper ε hε
      refine ⟨M, fun V _ T hT W hW hn hMW => ?_⟩
      have _ := hT.connected.nonempty
      apply hM V T hT.connected (fun _ => W) (fun _ => hW) hn
      rwa [maximumDelay_const_of_nonempty]
    · intro ε hε M
      obtain ⟨V, finite, G, hG, w, hw, hn, hMW, hRatio⟩ := lower ε hε M
      let _ := finite
      obtain ⟨v⟩ := hG.nonempty
      obtain ⟨T, hT, _, hdom⟩ := uniform_spanning_tree_dominates G hG w
      have hW := (hw v).trans_le (Finset.le_sup (f := w) (Finset.mem_univ v))
      exact ⟨V, finite, T, hT, maximumDelay w, hW, hn, hMW, hRatio.trans_le hdom⟩
  · intro ⟨upper, lower⟩
    constructor
    · intro ε hε
      obtain ⟨M, hM⟩ := upper ε hε
      refine ⟨M, fun V _ G hG w hw hn hMW => ?_⟩
      obtain ⟨v⟩ := hG.nonempty
      obtain ⟨T, hT, _, hdom⟩ := uniform_spanning_tree_dominates G hG w
      have hW := (hw v).trans_le (Finset.le_sup (f := w) (Finset.mem_univ v))
      exact hdom.trans (hM V T hT (maximumDelay w) hW hn hMW)
    · intro ε hε M
      obtain ⟨V, finite, T, hT, W, hW, hn, hMW, hr⟩ := lower ε hε M
      let _ := finite
      have _ := hT.connected.nonempty
      refine ⟨V, finite, T, hT.connected, (fun _ => W), (fun _ => hW), hn, ?_, hr⟩
      rwa [maximumDelay_const_of_nonempty]

end YuWeightedBurning
