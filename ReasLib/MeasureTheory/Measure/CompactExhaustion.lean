/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.CountablyCompact
import ReasLib.MeasureTheory.Measure.WeakTopology

/-!
# Measures on a compact exhaustion

A compact exhaustion partitions the ambient space into disjoint measurable layers.
Pushing forward and summing finite measures on those layers gives a locally finite
measure, since each exhaustion piece meets only finitely many layers.

For a sequence of families of subprobability measures on the compact pieces of a
metric space, diagonal extraction gives one subsequence that converges weakly on
every piece. The module also relates pullback to a piece to integration of tests
supported in that piece.
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal

universe u v

namespace MeasureTheory.FiniteMeasure

/-- Pulling back a finite measure of mass at most one preserves the mass bound. -/
theorem mass_comap_le_one {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) {μ : FiniteMeasure β} (hμ : μ.mass ≤ 1) :
    (μ.comap f).mass ≤ 1 :=
  (mass_comap_le f μ).trans hμ

/-- When the topological support of a continuous compactly supported test is contained in a
measurable set, its integral against the finite pullback to that set is the ambient integral. -/
theorem integral_comap_subtype_eq_of_tsupport_subset
    {E : Type u} [TopologicalSpace E] [MeasurableSpace E] {s : Set E}
    (hs : MeasurableSet s) (μ : FiniteMeasure E)
    (f : C_c(E, ℝ)) (hf : tsupport f ⊆ s) :
    ∫ x : s, f x ∂(μ.comap (Subtype.val : s → E) : Measure s) =
      ∫ x, f x ∂(μ : Measure E) := by
  have hsubtype :
      ∫ x : s, f x ∂(μ.comap (Subtype.val : s → E) : Measure s) =
        ∫ x in s, f x ∂(μ : Measure E) := by
    -- Proof comment: the finite restriction is the subtype pullback of the ambient
    -- measure.
    simpa only [FiniteMeasure.toMeasure_comap] using
      (integral_subtype_comap hs f : _)
  have hrestrict :
      ∫ x in s, f x ∂(μ : Measure E) = ∫ x, f x ∂(μ : Measure E) := by
    -- Proof comment: outside `s` the test vanishes, because its topological support is already
    -- contained in `s`.
    calc
      ∫ x in s, f x ∂(μ : Measure E) = ∫ x, Set.indicator s f x ∂(μ : Measure E) := by
        rw [integral_indicator hs]
      _ = ∫ x, f x ∂(μ : Measure E) := by
        refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
        by_cases hx : x ∈ s
        · simp [hx]
        · have hfx : f x = 0 := by
            by_contra hne
            exact hx (hf (subset_tsupport f hne))
          simp [hx, hfx]
  exact hsubtype.trans hrestrict

end MeasureTheory.FiniteMeasure

namespace CompactExhaustion

section

variable {E : Type u} [TopologicalSpace E]

/-- The initial layer is `K 0`. Each successor layer consists of the points newly added
in that compact exhaustion piece. -/
@[expose] def layer (K : CompactExhaustion E) : ℕ → Set E
  | 0 => K 0
  | n + 1 => K (n + 1) \ K n

/-- Every compact layer is contained in the corresponding compact
piece. -/
lemma layer_subset (K : CompactExhaustion E) (n : ℕ) :
    layer K n ⊆ K n := by
  -- Proof comment: this is immediate from the layer definition.
  cases n with
  | zero => exact subset_rfl
  | succ n => exact inter_subset_left

/-- Later compact layers are disjoint from earlier compact pieces. -/
lemma disjoint_piece_layer (K : CompactExhaustion E) {m n : ℕ} (hmn : m < n) :
    Disjoint (K m) (layer K n) := by
  -- Proof comment: once a point lies in an earlier compact piece, monotonicity of the exhaustion
  -- keeps it out of every strictly later layer.
  rcases n with _ | n
  · cases hmn
  · refine Set.disjoint_left.2 ?_
    intro x hx hm
    exact hm.2 (K.subset (Nat.lt_succ_iff.mp hmn) hx)

/-- Distinct compact layers are disjoint. -/
lemma pairwiseDisjoint_layer (K : CompactExhaustion E) :
    Pairwise fun m n ↦ Disjoint (layer K m) (layer K n) := by
  -- Proof comment: the earlier layer lies in the earlier compact piece, which is already disjoint
  -- from every later layer.
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (disjoint_piece_layer K hlt).mono_left (layer_subset K m)
  · exact (disjoint_piece_layer K hgt).symm.mono_right (layer_subset K n)

/-- The compact layers cover the whole space. -/
lemma iUnion_layer (K : CompactExhaustion E) :
    ⋃ n, layer K n = Set.univ := by
  -- Proof comment: place `x` in the first exhaustion piece that contains it; it then belongs to
  -- the corresponding new layer.
  ext x
  constructor
  · intro _
    trivial
  · intro _
    cases hfind : K.find x with
    | zero =>
        refine Set.mem_iUnion.2 ⟨0, ?_⟩
        simpa [layer, hfind] using K.mem_find x
    | succ n =>
        refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
        refine ⟨by simpa [layer, hfind] using K.mem_find x, ?_⟩
        intro hxPrev
        have hle : K.find x ≤ n := (K.mem_iff_find_le).mp hxPrev
        simp [hfind] at hle

/-- Include the `n`th compact exhaustion piece into the next one. -/
@[expose] def succInclusion (K : CompactExhaustion E) (n : ℕ) :
    ↥(K n) → ↥(K (n + 1)) :=
  fun x ↦ ⟨x, K.subset (Nat.le_succ n) x.2⟩

end

section

variable {E : Type u} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
  [BorelSpace E]

/-- Compact layers are measurable. -/
lemma measurableSet_layer (K : CompactExhaustion E) (n : ℕ) :
    MeasurableSet (layer K n) := by
  -- Proof comment: each layer is either a compact exhaustion piece or a measurable difference of
  -- two such pieces.
  cases n with
  | zero =>
      simpa [layer] using (K.isCompact 0).measurableSet
  | succ n =>
      simpa [layer] using
        (K.isCompact (n + 1)).measurableSet.diff (K.isCompact n).measurableSet

/-- The image of a measurable subset of `K n` stays measurable in
`K (n + 1)` under the canonical inclusion. -/
lemma measurableSet_image_succInclusion
    (K : CompactExhaustion E) (n : ℕ) {s : Set ↥(K n)} (hs : MeasurableSet s) :
    MeasurableSet (succInclusion K n '' s : Set ↥(K (n + 1))) := by
  -- Proof comment: the inclusion image is just the pullback of the measurable ambient image along
  -- the subtype coercion into `E`.
  have hs' : MeasurableSet (Subtype.val '' s : Set E) := by
    exact MeasurableSet.subtype_image ((K.isCompact n).measurableSet) hs
  have himage :
      (succInclusion K n '' s : Set ↥(K (n + 1))) =
        Subtype.val ⁻¹' (Subtype.val '' s : Set E) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, Subtype.ext hxy⟩
  rw [himage]
  exact measurable_subtype_coe hs'

/-- Restricting the `(n + 1)`st compact-piece finite measure back to
`K n` recovers the `n`th compact-piece finite measure. -/
lemma comap_piece_comap_succInclusion
    (K : CompactExhaustion E) (μ : FiniteMeasure E) (n : ℕ) :
    (μ.comap (Subtype.val : ↥(K (n + 1)) → E)).comap (succInclusion K n) =
      μ.comap (Subtype.val : ↥(K n) → E) := by
  apply FiniteMeasure.toMeasure_injective
  -- Proof comment: after coercing to measures, both sides are pullbacks of `(μ : Measure E)`, and
  -- the nested pullback collapses along the canonical subtype inclusion.
  change Measure.comap (succInclusion K n)
      (Measure.comap (Subtype.val : ↥(K (n + 1)) → E) (μ : Measure E)) =
    Measure.comap (Subtype.val : ↥(K n) → E) (μ : Measure E)
  have hcoe : (Subtype.val : ↥(K (n + 1)) → E) ∘ succInclusion K n =
      (Subtype.val : ↥(K n) → E) := by
    funext x
    rfl
  rw [Measure.comap_comap
    (f := succInclusion K n)
    (g := (Subtype.val : ↥(K (n + 1)) → E))
    (hf' := fun s hs ↦ measurableSet_image_succInclusion K n hs)
    (hg := Subtype.val_injective)
    (hg' := fun s hs ↦
      MeasurableSet.subtype_image ((K.isCompact (n + 1)).measurableSet) hs)
    (μ := (μ : Measure E)), hcoe]

/-- Recover an ambient measure by summing pushforwards of compact-layer
coordinates. -/
@[expose] noncomputable def layerSum
    (K : CompactExhaustion E)
    (u : (n : ℕ) → FiniteMeasure ↥(layer K n)) :
    Measure E :=
  Measure.sum fun n ↦
    (u n : Measure ↥(layer K n)).map Subtype.val

/-- The compact-layer recovery measure is locally finite because each exhaustion neighborhood is disjoint from all later layers. -/
theorem isLocallyFiniteMeasure_layerSum
    (K : CompactExhaustion E)
    (u : (n : ℕ) → FiniteMeasure ↥(layer K n)) :
    IsLocallyFiniteMeasure (layerSum K u) := by
  -- Proof comment: around `x`, choose one compact exhaustion piece `K N` already in the
  -- neighborhood filter. All later layers are disjoint from `K N`, so only finitely many finite
  -- layer measures contribute there.
  constructor
  intro x
  rcases K.exists_mem_nhds x with ⟨N, hKN⟩
  refine ⟨K N, hKN, ?_⟩
  rw [layerSum, Measure.sum_apply _ (K.isCompact N).measurableSet]
  have hzero :
      ∀ n ∉ Finset.range (N + 1),
        ((u n : Measure ↥(layer K n)).map Subtype.val) (K N) = 0 := by
    intro n hn
    have hNn : N < n := by
      exact Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hn)
    have hdisj :
        Disjoint (K N) (layer K n) :=
      disjoint_piece_layer K hNn
    have hpre :
        Subtype.val ⁻¹' K N = (∅ : Set ↥(layer K n)) := by
      ext y
      constructor
      · intro hy
        exact False.elim (hdisj.le_bot ⟨hy, y.2⟩)
      · intro hy
        simp at hy
    rw [Measure.map_apply measurable_subtype_coe (K.isCompact N).measurableSet, hpre, measure_empty]
  rw [tsum_eq_sum hzero]
  simp [measure_lt_top]

end

section

variable {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The subtype of subprobability finite measures on a compact
exhaustion piece is sequentially compact. -/
lemma isSeqCompact_subprobability_piece
    (K : CompactExhaustion E) (n : ℕ) :
    IsSeqCompact (Set.univ : Set {ν : FiniteMeasure ↥(K n) | ν.mass ≤ 1}) := by
  -- Local instance justification (proof-local temporary data): weak sequential compactness on the subtype uses compactness of this specific exhaustion piece.
  letI : CompactSpace ↥(K n) := isCompact_iff_compactSpace.mp (K.isCompact n)
  exact isSeqCompact_iff_isSeqCompact_univ.mp
    (FiniteMeasure.isSeqCompact_subprobability (E := ↥(K n)))

/-- A single diagonal subsequence makes every compact-piece coordinate
converge. -/
lemma exists_subseq_tendsto_subprobability
    (K : CompactExhaustion E)
    (u : ℕ → ∀ n, {ν : FiniteMeasure ↥(K n) | ν.mass ≤ 1}) :
    ∃ v : ∀ n, {ν : FiniteMeasure ↥(K n) | ν.mass ≤ 1},
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ n, Tendsto (fun k ↦ ((u (φ k) n).1 : FiniteMeasure ↥(K n))) atTop (𝓝 ((v n).1)) := by
  -- Proof comment: at stage `n`, extract a convergent subsequence for the `n`th compact-piece
  -- coordinate from the subsequence chosen at stage `n - 1`.
  have hstep :
      ∀ n (σ : ℕ → ℕ), StrictMono σ →
        ∃ ν : {ν : FiniteMeasure ↥(K n) | ν.mass ≤ 1},
          ∃ τ : ℕ → ℕ, StrictMono τ ∧
            Tendsto (fun k ↦ ((u (σ (τ k)) n).1 : FiniteMeasure ↥(K n))) atTop (𝓝 ((ν).1)) := by
    intro n σ hσ
    obtain ⟨ν, -, τ, hτ, hconv⟩ :=
      isSeqCompact_subprobability_piece (K := K) (n := n)
        (x := fun k ↦ u (σ k) n) (by intro k; trivial)
    refine ⟨ν, τ, hτ, ?_⟩
    simpa [Function.comp] using (tendsto_subtype_rng.1 hconv)
  let stage : ℕ → Σ' σ : ℕ → ℕ, StrictMono σ :=
    Nat.rec ⟨id, strictMono_id⟩ fun n prev ↦
      let h := hstep n prev.1 prev.2
      let τ : ℕ → ℕ := Classical.choose (Classical.choose_spec h)
      have hτ : StrictMono τ := (Classical.choose_spec (Classical.choose_spec h)).1
      ⟨prev.1 ∘ τ, prev.2.comp hτ⟩
  let τ : ℕ → ℕ → ℕ :=
    fun n ↦ Classical.choose (Classical.choose_spec (hstep n (stage n).1 (stage n).2))
  let v : ∀ n, {ν : FiniteMeasure ↥(K n) | ν.mass ≤ 1} :=
    fun n ↦ Classical.choose (hstep n (stage n).1 (stage n).2)
  have hτ : ∀ n, StrictMono (τ n) := by
    intro n
    exact (Classical.choose_spec
      (Classical.choose_spec (hstep n (stage n).1 (stage n).2))).1
  have hstage_succ : ∀ n, (stage (n + 1)).1 = (stage n).1 ∘ τ n := by
    intro n
    rfl
  have hstage_le :
      ∀ {m n : ℕ}, m ≤ n → ∀ k, (stage m).1 k ≤ (stage n).1 k := by
    intro m n hmn
    induction hmn with
    | refl =>
        intro k
        rfl
    | @step n hmn ih =>
        intro k
        calc
          (stage m).1 k ≤ (stage n).1 k := ih k
          _ ≤ ((stage n).1 ∘ τ n) k := by
            exact (stage n).2.monotone ((hτ n).id_le k)
          _ = (stage (n + 1)).1 k := by rw [hstage_succ n]
  have hstage_factor :
      ∀ {m n : ℕ}, m ≤ n → ∀ k, ∃ r, (stage n).1 k = (stage m).1 r := by
    intro m n hmn
    induction hmn with
    | refl =>
        intro k
        exact ⟨k, rfl⟩
    | @step n hmn ih =>
        intro k
        rcases ih ((τ n) k) with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [hstage_succ n]
        exact hr
  have hstage_conv :
      ∀ n,
        Tendsto (fun k ↦ ((u ((stage (n + 1)).1 k) n).1 : FiniteMeasure ↥(K n))) atTop
          (𝓝 ((v n).1)) := by
    intro n
    -- Proof comment: the chosen stage-`n` extraction converges exactly along the next nested
    -- subsequence.
    simpa [v, hstage_succ n, τ, Function.comp] using
      (Classical.choose_spec
        (Classical.choose_spec (hstep n (stage n).1 (stage n).2))).2
  let φ : ℕ → ℕ := fun k ↦ (stage (k + 1)).1 k
  have hφ : StrictMono φ := by
    intro a b hab
    -- Proof comment: later diagonal entries are computed in a later stage, which dominates every
    -- earlier stage pointwise and is itself strictly increasing in the sequence index.
    calc
      φ a = (stage (a + 1)).1 a := rfl
      _ ≤ (stage (b + 1)).1 a := by
        exact hstage_le (m := a + 1) (n := b + 1) (Nat.succ_le_succ (Nat.le_of_lt hab)) a
      _ < (stage (b + 1)).1 b := (stage (b + 1)).2 hab
      _ = φ b := rfl
  have htail_factor :
      ∀ n k, ∃ r, φ (n + k) = (stage (n + 1)).1 r := by
    intro n k
    rcases hstage_factor (Nat.succ_le_succ (Nat.le_add_right n k)) (n + k) with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    simpa [φ, Nat.add_assoc] using hr
  let ψ : ℕ → ℕ → ℕ := fun n k ↦ Classical.choose (htail_factor n k)
  have hψ_eq : ∀ n k, φ (n + k) = (stage (n + 1)).1 (ψ n k) := by
    intro n k
    exact Classical.choose_spec (htail_factor n k)
  have hψ : ∀ n, StrictMono (ψ n) := by
    intro n a b hab
    have hlt : φ (n + a) < φ (n + b) := hφ (Nat.add_lt_add_left hab n)
    have himage :
        (stage (n + 1)).1 (ψ n a) < (stage (n + 1)).1 (ψ n b) := by
      simpa [hψ_eq n a, hψ_eq n b] using hlt
    exact ((stage (n + 1)).2.lt_iff_lt).mp himage
  refine ⟨v, φ, hφ, ?_⟩
  intro n
  have htail :
      Tendsto (fun k ↦ ((u (φ (n + k)) n).1 : FiniteMeasure ↥(K n))) atTop
        (𝓝 ((v n).1)) := by
    -- Proof comment: every tail of the diagonal factors through the stage where coordinate `n`
    -- was frozen, so the stagewise convergence transfers by composition.
    have hstage_tail := (hstage_conv n).comp ((hψ n).tendsto_atTop)
    have hseq :
        (fun k ↦ ((u (φ (n + k)) n).1 : FiniteMeasure ↥(K n))) =
          (fun k ↦ ((u ((stage (n + 1)).1 k) n).1 : FiniteMeasure ↥(K n))) ∘ ψ n := by
      funext k
      change (u (φ (n + k)) n).1 = (u ((stage (n + 1)).1 (ψ n k)) n).1
      rw [hψ_eq n k]
    rw [hseq]
    exact hstage_tail
  have htail' :
      Tendsto (fun k ↦ ((u (φ (k + n)) n).1 : FiniteMeasure ↥(K n))) atTop
        (𝓝 ((v n).1)) := by
    simpa [add_comm, add_left_comm, add_assoc] using htail
  exact (tendsto_add_atTop_iff_nat n).1 htail'

end

end CompactExhaustion
