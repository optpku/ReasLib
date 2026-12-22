/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.VagueConvergence
public import ReasLib.MeasureTheory.Measure.WeakTopology
import ReasLib.MeasureTheory.Measure.CompactExhaustion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Abel

/-!
# Polishness of the vague topology on Radon measures

On a locally compact Polish metric space with its Borel σ-algebra, the space of
Radon measures with the vague topology is Polish. Successive differences of
continuous cutoffs for a compact exhaustion give compactly supported weights
that embed each Radon measure into a sequence of finite measures.

The range is closed in the countable product of finite-measure spaces. It consists
of sequences satisfying compatibility equations that recover each coordinate by
applying its weight to a finite sum of coordinates.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal Topology

universe u

namespace MeasureTheory.IsRadonMeasure

variable {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- On a locally compact Polish space, a Radon measure is finite on
compact sets. -/
private theorem radonMeasure_isFiniteMeasureOnCompacts
    [LocallyCompactSpace E] [PolishSpace E]
    (μ : { μ : Measure E // IsRadonMeasure μ }) :
    IsFiniteMeasureOnCompacts (μ : Measure E) := by
  infer_instance

/-- The pullback of a Radon measure to one compact-exhaustion piece is a
finite measure. -/
private theorem isFiniteMeasure_compactPieceRadonComap
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) :
    IsFiniteMeasure (Measure.comap Subtype.val (μ : Measure E) : Measure ↥(K n)) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply (K.isCompact n).measurableSet, Set.image_univ,
    Subtype.range_coe]
  exact (K.isCompact n).measure_lt_top

/-- Package the restriction of a Radon measure to a compact-exhaustion
piece as a finite measure on the compact subtype. -/
private def compactPieceRadonFiniteMeasure
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) :
    MeasureTheory.FiniteMeasure ↥(K n) :=
  ⟨Measure.comap Subtype.val (μ : Measure E),
    isFiniteMeasure_compactPieceRadonComap K μ n⟩

/-- If a compactly supported test is supported inside `K n`, then its
integral against a Radon measure depends only on the `n`th compact piece. -/
private theorem integral_compactPieceRadonFiniteMeasure_eq
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) (μ : { μ : Measure E // IsRadonMeasure μ }) {n : ℕ}
    (f : C_c(E, ℝ)) (hf : tsupport f ⊆ K n) :
    ∫ x : ↥(K n), f x ∂(compactPieceRadonFiniteMeasure K μ n : Measure ↥(K n)) =
      ∫ x, f x ∂(μ : Measure E) := by
  have hsubtype :
      ∫ x : ↥(K n), f x ∂(compactPieceRadonFiniteMeasure K μ n : Measure ↥(K n)) =
        ∫ x in K n, f x ∂(μ : Measure E) := by
    -- Proof comment: the compact-piece owner is exactly the pullback of `μ` to the compact
    -- subtype, so the integral rewrites by the standard `Subtype`-comap formula.
    simpa [compactPieceRadonFiniteMeasure] using
      (integral_subtype_comap ((K.isCompact n).measurableSet) f : _)
  have hrestrict :
      ∫ x in K n, f x ∂(μ : Measure E) = ∫ x, f x ∂(μ : Measure E) := by
    -- Proof comment: outside `K n`, the test vanishes because its topological support is already
    -- contained in `K n`.
    calc
      ∫ x in K n, f x ∂(μ : Measure E) = ∫ x, Set.indicator (K n) f x ∂(μ : Measure E) := by
        rw [integral_indicator ((K.isCompact n).measurableSet)]
      _ = ∫ x, f x ∂(μ : Measure E) := by
        refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
        by_cases hx : x ∈ K n
        · simp [hx]
        · have hfx : f x = 0 := by
            by_contra hne
            exact hx (hf (subset_tsupport f hne))
          simp [hx, hfx]
  exact hsubtype.trans hrestrict

/-- Compactly supported vague tests factor through one compact-piece
coordinate once the support is contained in that compact piece. -/
private theorem radonVagueIntegral_factorsThroughCompactPiece
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) (μ : { μ : Measure E // IsRadonMeasure μ }) {n : ℕ}
    (f : C_c(E, ℝ)) (hf : tsupport f ⊆ K n) :
    vagueIntegral f μ =
      ∫ x : ↥(K n), f x ∂(compactPieceRadonFiniteMeasure K μ n : Measure ↥(K n)) := by
  -- Proof comment: this is just the compact-piece integral identity rewritten through the owner
  -- definition of the vague test integral.
  symm
  simpa [vagueIntegral_apply] using
    integral_compactPieceRadonFiniteMeasure_eq K μ f hf

/-- The compact-piece coordinate map records the restriction of a Radon
measure to each compact exhaustion piece. -/
private def compactPieceRadonEmbedding
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) :
    { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n) :=
  fun μ n ↦ compactPieceRadonFiniteMeasure K μ n

/-- Restricting the `(n + 1)`st compact-piece Radon coordinate back to
`K n` recovers the `n`th compact-piece coordinate. -/
private theorem compactPieceRadonFiniteMeasure_restrict_succ
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) :
    (compactPieceRadonFiniteMeasure K μ (n + 1)).comap (K.succInclusion n) =
      compactPieceRadonFiniteMeasure K μ n := by
  apply FiniteMeasure.toMeasure_injective
  -- Proof comment: both sides are pullbacks of the same ambient Radon measure along nested subtype
  -- inclusions, so `Measure.comap_comap` collapses the tower.
  exact
    (Measure.comap_comap
      (f := K.succInclusion n)
      (g := (Subtype.val : ↥(K (n + 1)) → E))
      (hf' := fun s hs ↦ K.measurableSet_image_succInclusion n hs)
      (hg := Subtype.val_injective)
      (hg' := fun s hs ↦
        MeasurableSet.subtype_image ((K.isCompact (n + 1)).measurableSet) hs)
      (μ := (μ : Measure E)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- There exists a compactly supported continuous bump function that is
identically `1` on `K n`, has topological support inside `K (n + 1)`, and takes values in
`[0, 1]`. -/
private theorem exists_compactPieceBump
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) :
    ∃ f : C_c(E, ℝ), Set.EqOn f 1 (K n) ∧ tsupport f ⊆ K (n + 1) ∧
      ∀ x, f x ∈ Set.Icc 0 1 := by
  obtain ⟨g, hg_one, hg_compact, hg_support, hg_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  let f : C_c(E, ℝ) := ⟨g, hg_compact⟩
  -- Proof comment: the Urysohn bump already comes with compact topological support inside the next
  -- exhaustion piece and the standard `[0, 1]` bounds, so it packages directly as a compactly
  -- supported continuous map.
  exact ⟨f, hg_one, hg_support.trans interior_subset, hg_range⟩

/-- A monotone compactly supported cutoff family adapted to the compact
exhaustion, starting from `0` and reaching the value `1` on each exhaustion piece one step later.
-/
private def compactPieceCutoffFamily [LocallyCompactSpace E] (K : CompactExhaustion E) :
    ℕ → C_c(E, ℝ)
  | 0 => 0
  | n + 1 =>
      let b := Classical.choose (exists_compactPieceBump K n)
      compactPieceCutoffFamily K n ⊔ b

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every cutoff in the exhaustion-adapted family takes values in
`[0, 1]`. -/
private theorem compactPieceCutoffFamily_mem_Icc
    [LocallyCompactSpace E] (K : CompactExhaustion E) :
    ∀ n x, compactPieceCutoffFamily K n x ∈ Set.Icc 0 1 := by
  intro n
  induction n with
  | zero =>
      intro x
      simp [compactPieceCutoffFamily]
  | succ n ih =>
      intro x
      let b := Classical.choose (exists_compactPieceBump K n)
      have hb : b x ∈ Set.Icc 0 1 :=
        (Classical.choose_spec (exists_compactPieceBump K n)).2.2 x
      rcases ih x with ⟨hprev0, hprev1⟩
      rcases hb with ⟨hb0, hb1⟩
      -- Proof comment: the next cutoff is the pointwise maximum of the previous cutoff and one
      -- more `[0, 1]`-valued bump, so its values stay inside the same interval.
      simpa [compactPieceCutoffFamily, b] using
        (show max (compactPieceCutoffFamily K n x) (b x) ∈ Set.Icc 0 1 from
          ⟨le_trans hprev0 (le_max_left _ _), max_le hprev1 hb1⟩)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Each cutoff is supported inside the matching exhaustion piece. -/
private theorem compactPieceCutoffFamily_tsupport_subset
    [LocallyCompactSpace E] (K : CompactExhaustion E) :
    ∀ n, tsupport (compactPieceCutoffFamily K n) ⊆ K n := by
  intro n
  induction n with
  | zero =>
      -- Proof comment: the initial cutoff is identically zero, so its topological support is
      -- empty.
      simp [compactPieceCutoffFamily]
  | succ n ih =>
      let b := Classical.choose (exists_compactPieceBump K n)
      have hb :
          tsupport b ⊆ K (n + 1) :=
        (Classical.choose_spec (exists_compactPieceBump K n)).2.1
      have hsupp :
          Function.support (compactPieceCutoffFamily K (n + 1)) ⊆ K (n + 1) := by
        intro x hx
        by_contra hxK
        have hprev0 : compactPieceCutoffFamily K n x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hxmem
          exact hxK (K.subset (Nat.le_succ n) (ih hxmem))
        have hb0 : b x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hxmem
          exact hxK (hb hxmem)
        have hxne : compactPieceCutoffFamily K (n + 1) x ≠ 0 := by
          simpa [Function.support] using hx
        have hzero : compactPieceCutoffFamily K (n + 1) x = 0 := by
          change max (compactPieceCutoffFamily K n x) (b x) = 0
          simp [hprev0, hb0]
        exact hxne hzero
      -- Proof comment: outside `K (n + 1)`, both ingredients vanish, so the ordinary support is
      -- contained in `K (n + 1)`; closedness of the compact exhaustion then upgrades this to the
      -- topological support statement.
      rw [tsupport]
      exact (closure_mono hsupp).trans <| by
        rw [(K.isClosed (n + 1)).closure_eq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff family reaches the value `1` on each exhaustion piece one
step later. -/
private theorem compactPieceCutoffFamily_eqOn_one
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) :
    Set.EqOn (compactPieceCutoffFamily K (n + 1)) 1 (K n) := by
  let b := Classical.choose (exists_compactPieceBump K n)
  intro x hx
  have hb1 : b x = 1 :=
    (Classical.choose_spec (exists_compactPieceBump K n)).1 hx
  have hprev1 : compactPieceCutoffFamily K n x ≤ 1 :=
    (compactPieceCutoffFamily_mem_Icc K n x).2
  -- Proof comment: on `K n`, the new bump is already equal to `1`, so the pointwise maximum is
  -- forced to be `1` as well.
  change max (compactPieceCutoffFamily K n x) (b x) = 1
  rw [hb1, max_eq_right hprev1]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The exhaustion-adapted cutoff family is monotone. -/
private theorem monotone_compactPieceCutoffFamily
    [LocallyCompactSpace E] (K : CompactExhaustion E) :
    Monotone (compactPieceCutoffFamily K) := by
  intro m n hmn
  induction hmn with
  | refl =>
      exact le_rfl
  | @step n h ih =>
      let b := Classical.choose (exists_compactPieceBump K n)
      -- Proof comment: each successor cutoff is defined by taking the pointwise maximum with one
      -- more bump, so the family can only increase.
      refine fun x ↦ (ih x).trans ?_
      simp [compactPieceCutoffFamily]

/-- The annulus weights are the successive differences of the monotone
cutoff family. -/
private def annulusWeight [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) : C_c(E, ℝ) :=
  compactPieceCutoffFamily K (n + 1) - compactPieceCutoffFamily K n

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every annulus weight is nonnegative. -/
private theorem annulusWeight_nonneg
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) (x : E) :
    0 ≤ annulusWeight K n x := by
  -- Proof comment: the annulus weights are successive differences in a monotone cutoff family.
  exact sub_nonneg.mpr ((monotone_compactPieceCutoffFamily K) (Nat.le_succ n) x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Every annulus weight still takes values in `[0, 1]`. -/
private theorem annulusWeight_mem_Icc
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) (x : E) :
    annulusWeight K n x ∈ Set.Icc 0 1 := by
  constructor
  · exact annulusWeight_nonneg K n x
  · have hnext1 : compactPieceCutoffFamily K (n + 1) x ≤ 1 :=
      (compactPieceCutoffFamily_mem_Icc K (n + 1) x).2
    have hprev0 : 0 ≤ compactPieceCutoffFamily K n x :=
      (compactPieceCutoffFamily_mem_Icc K n x).1
    change compactPieceCutoffFamily K (n + 1) x - compactPieceCutoffFamily K n x ≤ 1
    linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- Each annulus weight is supported inside the next exhaustion piece. -/
private theorem annulusWeight_tsupport_subset
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) :
    tsupport (annulusWeight K n) ⊆ K (n + 1) := by
  rw [annulusWeight, tsupport]
  have hsupp : Function.support (annulusWeight K n) ⊆ K (n + 1) := by
    intro x hx
    by_contra hxK
    have hnext0 : compactPieceCutoffFamily K (n + 1) x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxmem
      exact hxK (compactPieceCutoffFamily_tsupport_subset K (n + 1) hxmem)
    have hprev0 : compactPieceCutoffFamily K n x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxmem
      exact hxK (K.subset (Nat.le_succ n) (compactPieceCutoffFamily_tsupport_subset K n hxmem))
    have hxne : annulusWeight K n x ≠ 0 := by
      simpa [Function.support] using hx
    have hzero : annulusWeight K n x = 0 := by
      simp [annulusWeight, hnext0, hprev0]
    exact hxne hzero
  -- Proof comment: both consecutive cutoffs already vanish outside `K (n + 1)`, so the
  -- difference does as well.
  exact (closure_mono hsupp).trans <| by
    rw [(K.isClosed (n + 1)).closure_eq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The annulus weights telescope back to the cutoff family. -/
private theorem sum_annulusWeight_eq_cutoff
    [LocallyCompactSpace E] (K : CompactExhaustion E) :
    ∀ N, Finset.sum (Finset.range N) (fun i ↦ annulusWeight K i) =
      compactPieceCutoffFamily K N := by
  intro N
  induction N with
  | zero =>
      simp [compactPieceCutoffFamily]
  | succ N ih =>
      calc
        Finset.sum (Finset.range (N + 1)) (fun i ↦ annulusWeight K i)
            = Finset.sum (Finset.range N) (fun i ↦ annulusWeight K i) + annulusWeight K N := by
                rw [Finset.sum_range_succ]
        _ = compactPieceCutoffFamily K N +
              (compactPieceCutoffFamily K (N + 1) - compactPieceCutoffFamily K N) := by
                rw [ih, annulusWeight]
        _ = compactPieceCutoffFamily K (N + 1) := by
                ext x
                abel

omit [MeasurableSpace E] [BorelSpace E] in
/-- The finite partial sums of the annulus weights form a partition of
unity on the matching exhaustion piece. -/
private theorem sum_annulusWeight_eqOn_one
    [LocallyCompactSpace E] (K : CompactExhaustion E) (N : ℕ) :
    Set.EqOn (Finset.sum (Finset.range (N + 1)) (fun i ↦ annulusWeight K i)) 1 (K N) := by
  intro x hx
  -- Proof comment: the annulus weights telescope to the `(N + 1)`st cutoff, and that cutoff is
  -- already equal to `1` on `K N`.
  simpa [compactPieceCutoffFamily_eqOn_one K N hx] using
    congrArg (fun g : C_c(E, ℝ) ↦ g x) (sum_annulusWeight_eq_cutoff K (N + 1))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Later annulus weights vanish on earlier exhaustion pieces. -/
private theorem annulusWeight_eq_zero_on_piece
    [LocallyCompactSpace E] (K : CompactExhaustion E) {N n : ℕ} (hn : N < n) :
    Set.EqOn (annulusWeight K n) 0 (K N) := by
  rcases n with _ | n
  · cases hn
  intro x hx
  have hxPrev : x ∈ K n := K.subset (Nat.le_of_lt_succ hn) hx
  have hcurr : compactPieceCutoffFamily K (n + 1) x = 1 :=
    compactPieceCutoffFamily_eqOn_one K n hxPrev
  have hxNext : x ∈ K (n + 1) := K.subset (Nat.le_succ n) hxPrev
  have hnext : compactPieceCutoffFamily K (n + 2) x = 1 :=
    compactPieceCutoffFamily_eqOn_one K (n + 1) hxNext
  -- Proof comment: once a point already belongs to an earlier compact piece, both consecutive
  -- cutoffs have stabilized to `1`, so their difference vanishes there.
  simp [annulusWeight, hcurr, hnext]

/-- The compact-piece coordinates separate Radon measures because every
compactly supported test already lives on one compact exhaustion piece. -/
private theorem compactPieceRadonEmbedding_injective
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) :
    Function.Injective (compactPieceRadonEmbedding K) := by
  intro μ ν hcoord
  apply Subtype.ext
  let hsep :
      IsSeparatingFamilyFor {μ : Measure E | IsRadonMeasure μ}
        (((↑) : C_c(E, ℝ) → E → ℝ) ''
          LipschitzTests.compactlySupported E) :=
    LipschitzTests.isSeparatingFamilyFor_radon_compact
  -- Proof comment: equality of every compact-piece coordinate forces equality of the integral of
  -- every compactly supported test, so the separating-family theorem identifies the measures.
  exact IsSeparatingFamilyFor.eq_of_forall_integral_eq hsep μ.2 ν.2 <| by
    intro g hg _ _
    rcases hg with ⟨g0, -, rfl⟩
    rcases K.exists_superset_of_isCompact g0.hasCompactSupport.isCompact with ⟨n, hgn⟩
    calc
      vagueIntegral g0 μ
          = ∫ x : ↥(K n), g0 x
              ∂(compactPieceRadonEmbedding K μ n : Measure ↥(K n)) := by
              simpa [compactPieceRadonEmbedding] using
                radonVagueIntegral_factorsThroughCompactPiece K μ g0 hgn
      _ = ∫ x : ↥(K n), g0 x
              ∂(compactPieceRadonEmbedding K ν n : Measure ↥(K n)) := by
              rw [congrFun hcoord n]
      _ = vagueIntegral g0 ν := by
              simpa [compactPieceRadonEmbedding] using
                (radonVagueIntegral_factorsThroughCompactPiece K ν g0 hgn).symm

/-- A Radon measure is finite on the compact layers. -/
private def compactLayerRadonFiniteMeasure
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) :
    MeasureTheory.FiniteMeasure ↥(K.layer n) :=
  ⟨Measure.comap Subtype.val (μ : Measure E), by
    -- Proof comment: the layer sits inside the compact piece `K n`, so its pullback mass is
    -- bounded by the finite mass of that compact exhaustion piece.
    refine ⟨?_⟩
    rw [show (Measure.comap Subtype.val (μ : Measure E)) Set.univ =
        (μ : Measure E) (K.layer n) by
          simpa using comap_subtype_coe_apply
            (K.measurableSet_layer n) (μ : Measure E)
            (Set.univ : Set ↥(K.layer n))]
    exact (measure_mono (K.layer_subset n)).trans_lt
      ((K.isCompact n).measure_lt_top)
  ⟩

/-- Package the compact-layer recovery measure as a Radon measure. -/
private def compactLayerRecovery
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K.layer n)) :
    { μ : Measure E // IsRadonMeasure μ } :=
  ⟨K.layerSum u, by
    have hloc := K.isLocallyFiniteMeasure_layerSum u
    exact (IsRadonMeasure.iff_isFiniteMeasureOnCompacts (K.layerSum u) hloc).mpr
      (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure E _ _ (K.layerSum u) hloc)⟩

/-- The compact-layer recovery map is a left inverse to the layer
restriction map on Radon measures. -/
private theorem compactLayerRecovery_leftInverse
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Function.LeftInverse
      (compactLayerRecovery K)
      (fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        fun n ↦ compactLayerRadonFiniteMeasure K μ n) := by
  intro μ
  apply Subtype.ext
  ext A hA
  -- Proof comment: the recovered measure is the countable sum of the disjoint restrictions to the
  -- compact layers, and these layers partition the whole space.
  have hmap :
      ∀ n,
        (((compactLayerRadonFiniteMeasure K μ n : MeasureTheory.FiniteMeasure
            ↥(K.layer n)) : Measure ↥(K.layer n)).map Subtype.val) A =
          (μ : Measure E) (A ∩ K.layer n) := by
    intro n
    simp [compactLayerRadonFiniteMeasure, map_comap_subtype_coe
      (K.measurableSet_layer n), Measure.restrict_apply hA]
  have hpair :
      Pairwise fun i j ↦ Disjoint (A ∩ K.layer i) (A ∩ K.layer j) :=
    (K.pairwiseDisjoint_layer).mono fun i j hij ↦
      hij.mono inf_le_right inf_le_right
  have hUnion :
      (⋃ n, A ∩ K.layer n) = A := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨n, hxn⟩
      exact hxn.1
    · intro hx
      rcases Set.mem_iUnion.1 (show x ∈ ⋃ n, K.layer n by
        simp [K.iUnion_layer]) with ⟨n, hxn⟩
      exact Set.mem_iUnion.2 ⟨n, ⟨hx, hxn⟩⟩
  calc
    ((compactLayerRecovery K
        (fun n ↦ compactLayerRadonFiniteMeasure K μ n) : { μ : Measure E // IsRadonMeasure μ })
        : Measure E) A
        = ∑' n, (((compactLayerRadonFiniteMeasure K μ n : MeasureTheory.FiniteMeasure
            ↥(K.layer n)) : Measure ↥(K.layer n)).map Subtype.val) A := by
          change K.layerSum
              (fun n ↦ compactLayerRadonFiniteMeasure K μ n) A = _
          rw [CompactExhaustion.layerSum, Measure.sum_apply _ hA]
    _ = ∑' n, (μ : Measure E) (A ∩ K.layer n) := by
          congr with n
          exact hmap n
    _ = (μ : Measure E) (⋃ n, A ∩ K.layer n) := by
          symm
          exact measure_iUnion hpair (fun n ↦ hA.inter (K.measurableSet_layer n))
    _ = (μ : Measure E) A := by rw [hUnion]

/-- The topology induced by the compact-piece coordinate map is finer
than the vague topology, because every vague test factors through one compact piece. -/
private theorem compactPieceRadonEmbedding_induced_le_vague
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) :
    TopologicalSpace.induced (compactPieceRadonEmbedding K) inferInstance ≤
      (inferInstance : TopologicalSpace { μ : Measure E // IsRadonMeasure μ }) := by
  rw [instTopologicalSpace, vagueTopology]
  refine le_iInf ?_
  intro f
  rcases K.exists_superset_of_isCompact f.hasCompactSupport.isCompact with ⟨n, hfn⟩
  let g : C(↥(K n), ℝ) :=
    { toFun := fun x ↦ f x
      continuous_toFun := f.continuous.comp continuous_subtype_val }
  have hfactor :
      vagueIntegral f =
        fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
          ∫ x, g x
            ∂(compactPieceRadonEmbedding K μ n : Measure ↥(K n)) := by
    funext μ
    -- Proof comment: once the support of `f` sits inside `K n`, the ambient vague integral is
    -- exactly the integral of the `n`th compact-piece coordinate.
    simpa [compactPieceRadonEmbedding, g] using
      radonVagueIntegral_factorsThroughCompactPiece K μ f hfn
  -- Local instance justification (proof-local temporary data): the finite-measure continuity theorem needs compactness of the selected exhaustion subtype.
  have : CompactSpace ↥(K n) := isCompact_iff_compactSpace.mp (K.isCompact n)
  let coordTopology : TopologicalSpace { μ : Measure E // IsRadonMeasure μ } :=
    TopologicalSpace.induced (compactPieceRadonEmbedding K) inferInstance
  have hcoord :
      @Continuous _ _ coordTopology inferInstance fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        compactPieceRadonEmbedding K μ n := by
    -- Proof comment: under the induced compact-piece topology, each coordinate projection is
    -- continuous by construction.
    change @Continuous _ _
      (TopologicalSpace.induced (compactPieceRadonEmbedding K) Pi.topologicalSpace) _
      ((fun u : (i : ℕ) → MeasureTheory.FiniteMeasure ↥(K i) ↦ u n) ∘
        compactPieceRadonEmbedding K)
    exact (continuous_apply n).comp continuous_induced_dom
  have hcont :
      @Continuous _ _ coordTopology inferInstance fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        ∫ x, g x
          ∂(compactPieceRadonEmbedding K μ n : Measure ↥(K n)) :=
    (FiniteMeasure.continuous_integral_continuousMap g).comp hcoord
  exact continuous_iff_le_induced.mp <| by
    simpa [hfactor] using hcont

/-- The annulus weight restricted to the next compact piece is a
nonnegative continuous density. -/
private def annulusWeightOnCompactPiece
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) :
    C(↥(K (n + 1)), NNReal) :=
  { toFun := fun x ↦ ⟨annulusWeight K n x, annulusWeight_nonneg K n x⟩
    continuous_toFun :=
      Continuous.subtype_mk
        ((annulusWeight K n).continuous.comp continuous_subtype_val)
        (fun x ↦ annulusWeight_nonneg K n x) }

/-- The annulus-weighted restriction of a compactly supported test to one
compact exhaustion piece. -/
private def weightedCompactPieceTest
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) (f : C_c(E, ℝ)) :
    C(↥(K (n + 1)), ℝ) :=
  { toFun := fun x ↦ annulusWeightOnCompactPiece K n x • f x
    continuous_toFun :=
      (annulusWeightOnCompactPiece K n).continuous.smul
        (f.continuous.comp continuous_subtype_val) }

omit [MeasurableSpace E] [BorelSpace E] in
/-- The support of the weighted test `annulusWeight K n * f` stays inside
`K (n + 1)`. -/
private theorem annulusWeight_mul_tsupport_subset
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) (f : C_c(E, ℝ)) :
    tsupport (annulusWeight K n * f) ⊆ K (n + 1) := by
  exact
    ((tsupport_mul_subset_left
      (f := ⇑(annulusWeight K n)) (g := ⇑f)).trans
        (annulusWeight_tsupport_subset K n))

/-- The `n`th annulus-weighted coordinate measure on the raw
compact-piece product. -/
private def compactPieceWeightedRecoverySummand
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) (n : ℕ) :
    Measure E :=
  Measure.map Subtype.val <|
    (u (n + 1) : Measure ↥(K (n + 1))).withDensity
      fun x ↦ ((annulusWeightOnCompactPiece K n x : NNReal) : ℝ≥0∞)

omit [BorelSpace E] in
/-- Evaluating one annulus-weighted recovery summand on a measurable set
rewrites directly to the restricted `withDensity` formula on the corresponding compact piece. -/
private theorem compactPieceWeightedRecoverySummand_apply
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) (n : ℕ) {s : Set E}
    (hs : MeasurableSet s) :
    compactPieceWeightedRecoverySummand K u n s =
      ∫⁻ x in Subtype.val ⁻¹' s,
        ((annulusWeightOnCompactPiece K n x : NNReal) : ℝ≥0∞)
          ∂(u (n + 1) : Measure ↥(K (n + 1))) := by
  -- Proof comment: unfold the pushforward summand once and then use the exact `withDensity_apply'`
  -- formula on the compact-piece coordinate measure.
  rw [compactPieceWeightedRecoverySummand, Measure.map_apply measurable_subtype_coe hs,
    withDensity_apply']

/-- The annulus-weighted recovery measure on the raw compact-piece
product. -/
private def compactPieceWeightedRecoveryMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) :
    Measure E :=
  Measure.sum (compactPieceWeightedRecoverySummand K u)

omit [BorelSpace E] in
/-- Each annulus-weighted summand is dominated by the corresponding raw
compact-piece coordinate measure after mapping to `E`. -/
private theorem compactPieceWeightedRecoverySummand_le
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) (n : ℕ) :
    compactPieceWeightedRecoverySummand K u n ≤
      Measure.map Subtype.val (u (n + 1) : Measure ↥(K (n + 1))) := by
  refine Measure.map_mono ?_ measurable_subtype_coe
  calc
    (u (n + 1) : Measure ↥(K (n + 1))).withDensity
        (fun x ↦ ((annulusWeightOnCompactPiece K n x : NNReal) : ℝ≥0∞))
      ≤ (u (n + 1) : Measure ↥(K (n + 1))).withDensity 1 := by
          -- Proof comment: the annulus density takes values in `[0, 1]`, so weighting can only
          -- decrease the source compact-piece measure.
          refine withDensity_mono <| Filter.Eventually.of_forall fun x ↦ ?_
          change ((annulusWeightOnCompactPiece K n x : NNReal) : ℝ≥0∞) ≤ (1 : ℝ≥0∞)
          rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
          change annulusWeight K n x ≤ (1 : ℝ)
          exact (annulusWeight_mem_Icc K n x).2
    _ = (u (n + 1) : Measure ↥(K (n + 1))) := by rw [withDensity_one]

/-- Later annulus-weighted recovery summands give zero mass to earlier
compact exhaustion pieces. -/
private theorem compactPieceWeightedRecoverySummand_eq_zero_on_piece
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) {N n : ℕ} (hn : N < n) :
    compactPieceWeightedRecoverySummand K u n (K N) = 0 := by
  -- Proof comment: on `K N`, the annulus weight for every later index `n` is already zero, so the
  -- `withDensity` formula collapses to a zero set integral.
  rw [compactPieceWeightedRecoverySummand_apply K u n (K.isCompact N).measurableSet]
  rw [setLIntegral_eq_zero_iff
      (measurable_subtype_coe ((K.isCompact N).measurableSet))
      ((annulusWeightOnCompactPiece K n).continuous.measurable.coe_nnreal_ennreal)]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    have hzero : annulusWeight K n x = 0 := annulusWeight_eq_zero_on_piece K hn hx
    have hzeroNN : (annulusWeightOnCompactPiece K n x : NNReal) = 0 := by
      exact NNReal.eq hzero
    simpa using congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) hzeroNN

/-- The annulus-weighted recovery measure is locally finite because only
finitely many annuli meet a fixed compact exhaustion piece. -/
private theorem isLocallyFiniteMeasure_compactPieceWeightedRecoveryMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) :
    IsLocallyFiniteMeasure (compactPieceWeightedRecoveryMeasure K u) := by
  constructor
  intro x
  rcases K.exists_mem_nhds x with ⟨N, hKN⟩
  refine ⟨K N, hKN, ?_⟩
  rw [compactPieceWeightedRecoveryMeasure, Measure.sum_apply _ (K.isCompact N).measurableSet]
  have hzero :
      ∀ n ∉ Finset.range (N + 1),
        compactPieceWeightedRecoverySummand K u n (K N) = 0 := by
    intro n hn
    exact compactPieceWeightedRecoverySummand_eq_zero_on_piece K u <|
      Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hn)
  rw [tsum_eq_sum hzero]
  -- Proof comment: only finitely many annulus summands survive on `K N`, and each surviving
  -- summand is bounded by the corresponding raw compact-piece coordinate measure.
  have hbound :
      Finset.sum (Finset.range (N + 1)) (fun i ↦ compactPieceWeightedRecoverySummand K u i (K N))
        ≤ Finset.sum (Finset.range (N + 1))
            (fun i ↦ Measure.map Subtype.val (u (i + 1) : Measure ↥(K (i + 1))) (K N)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact (compactPieceWeightedRecoverySummand_le K u i) (K N)
  have hfinite :
      Finset.sum (Finset.range (N + 1))
          (fun i ↦ Measure.map Subtype.val (u (i + 1) : Measure ↥(K (i + 1))) (K N)) < ∞ := by
    simp [measure_lt_top]
  exact lt_of_le_of_lt hbound hfinite

/-- The annulus-weighted recovery measure is Radon because the preceding
local-finiteness result lets the standard owner instance package it as a Radon measure. -/
private theorem isRadonMeasure_compactPieceWeightedRecoveryMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) :
    IsRadonMeasure (compactPieceWeightedRecoveryMeasure K u) := by
  -- Local instance justification (proof-local temporary data): the Radon owner law uses local finiteness of this particular recovered measure.
  let : IsLocallyFiniteMeasure (compactPieceWeightedRecoveryMeasure K u) :=
    isLocallyFiniteMeasure_compactPieceWeightedRecoveryMeasure K u
  -- Proof comment: on locally compact Polish spaces, locally finite Borel measures are Radon.
  exact IsRadonMeasure.of_owner _

/-- Package the annulus-weighted recovery measure as a Radon measure. -/
private def compactPieceWeightedRecovery
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    ((n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) → { μ : Measure E // IsRadonMeasure μ } :=
  fun u ↦
    ⟨compactPieceWeightedRecoveryMeasure K u,
      isRadonMeasure_compactPieceWeightedRecoveryMeasure K u⟩

/-- Integrating a compactly supported test against one annulus-weighted
summand is the same as integrating the weighted restriction against the corresponding coordinate. -/
private theorem integral_compactPieceWeightedRecoverySummand_eq
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) (n : ℕ) (f : C_c(E, ℝ)) :
    ∫ x, f x ∂(compactPieceWeightedRecoverySummand K u n) =
      ∫ x : ↥(K (n + 1)), weightedCompactPieceTest K n f x
        ∂(u (n + 1) : Measure ↥(K (n + 1))) := by
  -- Proof comment: first pull the ambient integral back along the subtype embedding, then rewrite
  -- the weighted measure integral by the standard `withDensity` Bochner formula.
  rw [compactPieceWeightedRecoverySummand,
    MeasurableEmbedding.integral_map
      (MeasurableEmbedding.subtype_coe ((K.isCompact (n + 1)).measurableSet))]
  simpa [weightedCompactPieceTest] using
    (integral_withDensity_eq_integral_smul
      (μ := (u (n + 1) : Measure ↥(K (n + 1))))
      (f_meas := (annulusWeightOnCompactPiece K n).continuous.measurable)
      (g := fun x : ↥(K (n + 1)) ↦ f x))

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the support of `f` is already contained in `K N`, then every
later weighted compact-piece test vanishes identically. -/
private theorem weightedCompactPieceTest_eq_zero_of_tsupport_subset
    [LocallyCompactSpace E] (K : CompactExhaustion E) (f : C_c(E, ℝ))
    {N i : ℕ} (hf : tsupport f ⊆ K N) (hNi : N < i) :
    weightedCompactPieceTest K i f = 0 := by
  ext x
  by_cases hx : ((x : ↥(K (i + 1))) : E) ∈ K N
  · -- Proof comment: on the earlier compact piece, the later annulus weight is already zero.
    have hzero : annulusWeight K i x = 0 := annulusWeight_eq_zero_on_piece K hNi hx
    have hzero' : (annulusWeightOnCompactPiece K i x : NNReal) = 0 := by
      exact NNReal.eq hzero
    change (annulusWeightOnCompactPiece K i x : NNReal) • f x = 0
    rw [hzero']
    exact zero_smul NNReal (f x)
  · -- Proof comment: away from `K N`, the support hypothesis forces the original test to vanish.
    have hfx : f x = 0 := by
      by_contra hne
      exact hx (hf (subset_tsupport f hne))
    simp [weightedCompactPieceTest, hfx]

/-- The weighted coordinate integral of the compact-piece embedding is
the ambient vague integral of the corresponding annulus-weighted test. -/
private theorem radonVagueIntegral_annulusWeight_mul_eq_weightedCompactPieceIntegral
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (μ : { μ : Measure E // IsRadonMeasure μ }) (i : ℕ) (f : C_c(E, ℝ)) :
    vagueIntegral (annulusWeight K i * f) μ =
      ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
        ∂(compactPieceRadonEmbedding K μ (i + 1) : Measure ↥(K (i + 1))) := by
  -- Proof comment: the annulus-weighted test is supported inside `K (i + 1)`, so the owner
  -- compact-piece factorization lemma applies directly.
  exact radonVagueIntegral_factorsThroughCompactPiece K μ (annulusWeight K i * f)
    (annulusWeight_mul_tsupport_subset K i f)

/-- If `tsupport f ⊆ K N`, then integrating `f` against the
annulus-weighted recovery measure reduces to a finite weighted sum over the first `N + 1`
compact-piece coordinates. -/
private theorem radonVagueIntegral_compactPieceWeightedRecovery_eq_sum
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n))
    (f : C_c(E, ℝ)) {N : ℕ} (hf : tsupport f ⊆ K N) :
    vagueIntegral f (compactPieceWeightedRecovery K u) =
      Finset.sum (Finset.range (N + 1)) fun i ↦
        ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
          ∂(u (i + 1) : Measure ↥(K (i + 1))) := by
  -- Local instance justification (proof-local temporary data): integrability of the compactly supported test uses local finiteness of this constructed recovery measure.
  let : IsLocallyFiniteMeasure (compactPieceWeightedRecoveryMeasure K u) :=
    IsRadonMeasure.locallyFinite (isRadonMeasure_compactPieceWeightedRecoveryMeasure K u)
  have hfInt : Integrable f (compactPieceWeightedRecoveryMeasure K u) := f.integrable
  have hsum :
      vagueIntegral f (compactPieceWeightedRecovery K u) =
        ∑' i,
          ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
            ∂(u (i + 1) : Measure ↥(K (i + 1))) := by
    -- Proof comment: expand the recovery measure as a countable sum, then rewrite each summand
    -- integral by the dedicated coordinate formula.
    calc
      vagueIntegral f (compactPieceWeightedRecovery K u)
          = ∫ x, f x ∂(compactPieceWeightedRecoveryMeasure K u) := by
              rfl
      _ = ∑' i, ∫ x, f x ∂(compactPieceWeightedRecoverySummand K u i) := by
            rw [compactPieceWeightedRecoveryMeasure, integral_sum_measure hfInt]
      _ = ∑' i,
            ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
              ∂(u (i + 1) : Measure ↥(K (i + 1))) := by
            congr with i
            exact integral_compactPieceWeightedRecoverySummand_eq K u i f
  have hzero :
      ∀ i ∉ Finset.range (N + 1),
        ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
          ∂(u (i + 1) : Measure ↥(K (i + 1))) = 0 := by
    intro i hi
    have hNi : N < i := Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hi)
    -- Proof comment: once the weighted test is identically zero, the corresponding tail integral
    -- vanishes by simplification.
    rw [weightedCompactPieceTest_eq_zero_of_tsupport_subset K f hf hNi]
    simp
  -- Proof comment: the support condition kills the infinite tail, leaving the finite prefix sum.
  rw [hsum, tsum_eq_sum hzero]

/-- The annulus-weighted recovery map is a left inverse to the
compact-piece embedding. -/
private theorem compactPieceWeightedRecovery_leftInverse
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Function.LeftInverse (compactPieceWeightedRecovery K) (compactPieceRadonEmbedding K) := by
  intro μ
  apply Subtype.ext
  let hsep :
      IsSeparatingFamilyFor {μ : Measure E | IsRadonMeasure μ}
        (((↑) : C_c(E, ℝ) → E → ℝ) ''
          LipschitzTests.compactlySupported E) :=
    LipschitzTests.isSeparatingFamilyFor_radon_compact
  -- Proof comment: compare the recovered and original Radon measures through all compactly
  -- supported separating tests.
  exact IsSeparatingFamilyFor.eq_of_forall_integral_eq hsep
    (compactPieceWeightedRecovery K (compactPieceRadonEmbedding K μ)).2 μ.2 <| by
    intro g hg _ _
    rcases hg with ⟨g0, -, rfl⟩
    rcases K.exists_superset_of_isCompact g0.hasCompactSupport.isCompact with ⟨N, hgN⟩
    have hIntAnnulus :
        ∀ i ∈ Finset.range (N + 1),
          Integrable (fun x ↦ (annulusWeight K i * g0) x) (μ : Measure E) := by
      intro i hi
      change Integrable (⇑(annulusWeight K i * g0)) (μ : Measure E)
      exact (annulusWeight K i * g0).integrable
    calc
      vagueIntegral g0
          (compactPieceWeightedRecovery K (compactPieceRadonEmbedding K μ))
          = Finset.sum (Finset.range (N + 1)) fun i ↦
              ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i g0 x
                ∂(compactPieceRadonEmbedding K μ (i + 1) : Measure ↥(K (i + 1))) := by
              exact radonVagueIntegral_compactPieceWeightedRecovery_eq_sum
                K (compactPieceRadonEmbedding K μ) g0 hgN
      _ = Finset.sum (Finset.range (N + 1))
            (fun i ↦ vagueIntegral (annulusWeight K i * g0) μ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            symm
            exact radonVagueIntegral_annulusWeight_mul_eq_weightedCompactPieceIntegral K μ i g0
      _ = vagueIntegral
            (Finset.sum (Finset.range (N + 1)) fun i ↦ annulusWeight K i * g0) μ := by
            calc
              Finset.sum (Finset.range (N + 1))
                  (fun i ↦ vagueIntegral (annulusWeight K i * g0) μ)
                  = Finset.sum (Finset.range (N + 1))
                      (fun i ↦ ∫ x, (annulusWeight K i * g0) x ∂(μ : Measure E)) := by
                      simp [vagueIntegral_apply]
              _ = ∫ x, (Finset.sum (Finset.range (N + 1))
                      fun i ↦ (annulusWeight K i * g0) x)
                      ∂(μ : Measure E) := by
                      symm
                      exact integral_finsetSum (s := Finset.range (N + 1))
                        (f := fun i x ↦ (annulusWeight K i * g0) x) hIntAnnulus
              _ = vagueIntegral
                    (Finset.sum (Finset.range (N + 1)) fun i ↦ annulusWeight K i * g0) μ := by
                      rw [vagueIntegral_apply]
                      congr with x
                      simp
      _ = vagueIntegral
            ((Finset.sum (Finset.range (N + 1)) fun i ↦ annulusWeight K i) * g0) μ := by
            congr 1
            ext x
            simp [Finset.sum_mul]
      _ = vagueIntegral g0 μ := by
            rw [vagueIntegral_apply]
            refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
            by_cases hx : x ∈ K N
            · -- Proof comment: on `K N`, the annulus weights sum to `1`.
              simp [sum_annulusWeight_eqOn_one K N hx]
            · -- Proof comment: outside `K N`, the original compactly supported test already
              -- vanishes by the support containment.
              have hgx : g0 x = 0 := by
                by_contra hne
                exact hx (hgN (subset_tsupport g0 hne))
              simp [hgx]

/-- The annulus-weighted recovery map is continuous for the vague
topology because every vague test becomes a finite sum of coordinate integrals. -/
private theorem continuous_compactPieceWeightedRecovery
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Continuous
      (compactPieceWeightedRecovery K :
        ((n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) →
          { μ : Measure E // IsRadonMeasure μ }) := by
  rw [instTopologicalSpace, vagueTopology]
  refine continuous_iInf_rng.2 fun f ↦ ?_
  rw [continuous_induced_rng]
  rcases K.exists_superset_of_isCompact f.hasCompactSupport.isCompact with ⟨N, hfN⟩
  have hEq :
      (fun u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n) ↦
        vagueIntegral f (compactPieceWeightedRecovery K u)) =
        fun u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n) ↦
          Finset.sum (Finset.range (N + 1)) fun i ↦
            ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
              ∂(u (i + 1) : Measure ↥(K (i + 1))) := by
    funext u
    exact radonVagueIntegral_compactPieceWeightedRecovery_eq_sum K u f hfN
  have hEq' :
      vagueIntegral f ∘ compactPieceWeightedRecovery K =
        fun u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n) ↦
          Finset.sum (Finset.range (N + 1)) fun i ↦
            ∫ x : ↥(K (i + 1)), weightedCompactPieceTest K i f x
              ∂(u (i + 1) : Measure ↥(K (i + 1))) := by
    exact hEq
  -- Proof comment: once the vague test integral is rewritten as a finite sum of coordinate
  -- integrals, continuity follows termwise from the compact-factor finite-measure API.
  rw [hEq']
  refine continuous_finsetSum _ fun i hi ↦ ?_
  -- Local instance justification (proof-local temporary data): continuity of the coordinate integral uses compactness of this selected exhaustion subtype.
  have : CompactSpace ↥(K (i + 1)) := isCompact_iff_compactSpace.mp (K.isCompact (i + 1))
  exact
    (FiniteMeasure.continuous_integral_continuousMap (weightedCompactPieceTest K i f)).comp
      (continuous_apply (i + 1))

omit [BorelSpace E] in
/-- Each annulus-weighted recovery summand is finite because it is
dominated by the corresponding mapped compact-piece finite measure. -/
private theorem isFiniteMeasure_compactPieceWeightedRecoverySummand
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) (n : ℕ) :
    IsFiniteMeasure (compactPieceWeightedRecoverySummand K u n) := by
  let ν : Measure ↥(K (n + 1)) := (u (n + 1) : Measure ↥(K (n + 1)))
  -- Proof comment: the annulus density is bounded by `1`, so the summand sits below a finite
  -- mapped compact-piece measure.
  exact MeasureTheory.isFiniteMeasure_of_le _ (compactPieceWeightedRecoverySummand_le K u n)

/-- The `n`th annulus-weighted piece of a Radon measure, viewed as an
ambient finite measure on `E`. -/
private def compactPieceWeightedFiniteMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) :
    MeasureTheory.FiniteMeasure E :=
  ⟨compactPieceWeightedRecoverySummand K (compactPieceRadonEmbedding K μ) n,
    isFiniteMeasure_compactPieceWeightedRecoverySummand K
      (compactPieceRadonEmbedding K μ) n⟩

/-- Integrating a bounded continuous test against one weighted finite
coordinate is the same as integrating the compactly supported weighted test against the original
Radon measure. -/
private theorem integral_compactPieceWeightedFiniteMeasure_eq
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) (g : E →ᵇ ℝ) :
    ∫ x, g x ∂((compactPieceWeightedFiniteMeasure K μ n : MeasureTheory.FiniteMeasure E) : Measure E) =
      vagueIntegral (g • annulusWeight K n) μ := by
  let f : C_c(E, ℝ) := g • annulusWeight K n
  have hf :
      tsupport f ⊆ K (n + 1) := by
    -- Proof comment: multiplying by the compactly supported annulus weight keeps the same compact
    -- control on the weighted test.
    simpa [f] using
      (tsupport_smul_subset_right g (annulusWeight K n)).trans
        (annulusWeight_tsupport_subset K n)
  -- Proof comment: unfold the weighted coordinate once, rewrite it by the compact-piece
  -- `withDensity` formula, and then recognize the resulting compactly supported ambient test.
  calc
    ∫ x, g x ∂((compactPieceWeightedFiniteMeasure K μ n : MeasureTheory.FiniteMeasure E) : Measure E)
      = ∫ x, g x
          ∂(compactPieceWeightedRecoverySummand K (compactPieceRadonEmbedding K μ) n) := by
            rfl
    _ = ∫ x : ↥(K (n + 1)), (annulusWeightOnCompactPiece K n x : NNReal) • g x
          ∂(compactPieceRadonEmbedding K μ (n + 1) : Measure ↥(K (n + 1))) := by
            rw [compactPieceWeightedRecoverySummand,
              MeasurableEmbedding.integral_map
                (MeasurableEmbedding.subtype_coe ((K.isCompact (n + 1)).measurableSet))]
            simpa using
              (integral_withDensity_eq_integral_smul
                (μ := (compactPieceRadonEmbedding K μ (n + 1) :
                  Measure ↥(K (n + 1))))
                (f_meas := (annulusWeightOnCompactPiece K n).continuous.measurable)
                (g := fun x : ↥(K (n + 1)) ↦ g x))
    _ = ∫ x : ↥(K (n + 1)), f x
          ∂(compactPieceRadonEmbedding K μ (n + 1) : Measure ↥(K (n + 1))) := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
            change annulusWeight K n x * g x = g x * annulusWeight K n x
            exact mul_comm _ _
    _ = vagueIntegral f μ := by
          symm
          exact radonVagueIntegral_factorsThroughCompactPiece K μ f hf
    _ = vagueIntegral (g • annulusWeight K n) μ := by
          rfl

/-- Every annulus-weighted finite-measure coordinate is continuous for
the vague topology. -/
private theorem continuous_compactPieceWeightedFiniteMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) (n : ℕ) :
    Continuous
      (fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        compactPieceWeightedFiniteMeasure K μ n) := by
  rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have hEq :
      (fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        ∫ x, g x
          ∂((compactPieceWeightedFiniteMeasure K μ n : MeasureTheory.FiniteMeasure E) : Measure E)) =
        vagueIntegral (g • annulusWeight K n) := by
    funext μ
    exact integral_compactPieceWeightedFiniteMeasure_eq K μ n g
  -- Proof comment: once the weighted coordinate integral is rewritten as one vague test integral,
  -- continuity is built into the definition of the vague topology.
  rw [hEq]
  exact continuous_iff_le_induced.mpr <| by
    rw [instTopologicalSpace, vagueTopology]
    exact iInf_le _ (g • annulusWeight K n)

/-- The full annulus-weighted coordinate map into ambient finite-measure
factors. -/
private def compactPieceWeightedEmbedding
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E :=
  fun μ n ↦ compactPieceWeightedFiniteMeasure K μ n

/-- The annulus-weighted coordinate map is continuous for the vague
topology because each coordinate is a single vague test integral packaged as a finite measure. -/
private theorem continuous_compactPieceWeightedEmbedding
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Continuous
      (compactPieceWeightedEmbedding K :
        { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E) := by
  -- Proof comment: the product topology is coordinatewise, so the preceding one-coordinate
  -- continuity result upgrades immediately to the full weighted embedding.
  refine continuous_pi ?_
  intro n
  exact continuous_compactPieceWeightedFiniteMeasure K n

/-- The countable product of ambient finite-measure spaces is Polish once
`E` is locally compact and Polish. -/
private theorem compactPieceWeightedProduct_polish
    [LocallyCompactSpace E] [PolishSpace E] :
    PolishSpace ((n : ℕ) → MeasureTheory.FiniteMeasure E) := by
  -- Proof comment: each factor is already Polish, and countable products preserve Polishness.
  infer_instance

/-- A compactly supported vague test is a finite sum of annulus-weighted
coordinate integrals of the weighted embedding. -/
private theorem radonVagueIntegral_factorsThroughWeightedEmbedding
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (f : C_c(E, ℝ)) {N : ℕ} (hfN : tsupport f ⊆ K N) :
    vagueIntegral f =
      fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        Finset.sum (Finset.range (N + 1)) fun i ↦
          ∫ x, f.toBoundedContinuousFunction x
            ∂((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E) := by
  funext μ
  symm
  calc
    Finset.sum (Finset.range (N + 1)) (fun i ↦
        ∫ x, f.toBoundedContinuousFunction x
          ∂((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E))
      = Finset.sum (Finset.range (N + 1)) (fun i ↦
          vagueIntegral (f.toBoundedContinuousFunction • annulusWeight K i) μ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            -- Proof comment: each weighted coordinate is defined so that integrating a bounded
            -- test against it is the same as integrating the annulus-weighted test against `μ`.
            simpa [compactPieceWeightedEmbedding] using
              (integral_compactPieceWeightedFiniteMeasure_eq K μ i
                f.toBoundedContinuousFunction)
    _ = vagueIntegral
          (Finset.sum (Finset.range (N + 1)) fun i ↦
            f.toBoundedContinuousFunction • annulusWeight K i) μ := by
              have hInt :
                  ∀ i ∈ Finset.range (N + 1),
                    Integrable
                      (fun x ↦ (f.toBoundedContinuousFunction • annulusWeight K i) x)
                      (μ : Measure E) := by
                intro i hi
                exact (f.toBoundedContinuousFunction • annulusWeight K i).integrable
              -- Proof comment: the finite sum of coordinate integrals is the integral of the
              -- finite sum of the corresponding compactly supported tests.
              simp only [vagueIntegral]
              simpa using (integral_finsetSum (Finset.range (N + 1)) hInt).symm
    _ = vagueIntegral f μ := by
          congr 1
          ext x
          by_cases hx : x ∈ K N
          · have hsum : (Finset.sum (Finset.range (N + 1)) fun i ↦ annulusWeight K i) x = 1 := by
              simpa using (sum_annulusWeight_eqOn_one K N hx)
            have hsum' :
                Finset.sum (Finset.range (N + 1)) (fun i ↦ annulusWeight K i x) = 1 := by
              simpa using hsum
            -- Proof comment: on the supporting compact piece, the annulus partition of unity sums
            -- to `1`, so the weighted finite sum collapses back to `f`.
            calc
              (Finset.sum (Finset.range (N + 1)) fun i ↦
                  f.toBoundedContinuousFunction • annulusWeight K i) x
                  =
                    Finset.sum (Finset.range (N + 1))
                      (fun i ↦ f.toBoundedContinuousFunction x * annulusWeight K i x) := by
                        simp
              _ =
                    f.toBoundedContinuousFunction x *
                      Finset.sum (Finset.range (N + 1)) (fun i ↦ annulusWeight K i x) := by
                      rw [Finset.mul_sum]
              _ = f.toBoundedContinuousFunction x := by rw [hsum', mul_one]
              _ = f x := by
                    simp [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply]
          · have hfx : f x = 0 := by
              by_contra hne
              exact hx (hfN (subset_tsupport f hne))
            -- Proof comment: outside the supporting compact piece, `f` already vanishes, so every
            -- annulus-weighted summand vanishes as well.
            simp [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, hfx]

/-- The topology induced by the annulus-weighted coordinate map is finer
than the vague topology, because every vague test is a finite sum of weighted coordinate tests. -/
private theorem compactPieceWeightedEmbedding_induced_le_vague
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    TopologicalSpace.induced (compactPieceWeightedEmbedding K) inferInstance ≤
      (inferInstance : TopologicalSpace { μ : Measure E // IsRadonMeasure μ }) := by
  rw [instTopologicalSpace, vagueTopology]
  refine le_iInf ?_
  intro f
  rcases K.exists_superset_of_isCompact f.hasCompactSupport.isCompact with ⟨N, hfN⟩
  have hfactor := radonVagueIntegral_factorsThroughWeightedEmbedding K f hfN
  let coordTopology : TopologicalSpace { μ : Measure E // IsRadonMeasure μ } :=
    TopologicalSpace.induced (compactPieceWeightedEmbedding K) inferInstance
  have hcoord :
      ∀ i : ℕ,
        @Continuous _ _ coordTopology inferInstance fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
          compactPieceWeightedEmbedding K μ i := by
    intro i
    -- Proof comment: under the induced topology, each product coordinate is continuous by
    -- construction.
    change @Continuous _ _
      (TopologicalSpace.induced (compactPieceWeightedEmbedding K) Pi.topologicalSpace) _
      ((fun u : ℕ → MeasureTheory.FiniteMeasure E ↦ u i) ∘ compactPieceWeightedEmbedding K)
    exact (continuous_apply i).comp continuous_induced_dom
  have hcont :
      @Continuous _ _ coordTopology inferInstance fun μ : { μ : Measure E // IsRadonMeasure μ } ↦
        Finset.sum (Finset.range (N + 1)) fun i ↦
          ∫ x, f.toBoundedContinuousFunction x
            ∂((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E) := by
    -- Proof comment: the factorization from the previous lemma is a finite sum of continuous
    -- coordinate integrals in the product topology.
    refine continuous_finsetSum _ fun i hi ↦ ?_
    exact (FiniteMeasure.continuous_integral_boundedContinuousFunction
        f.toBoundedContinuousFunction).comp (hcoord i)
  exact continuous_iff_le_induced.mp <| by
    simpa [hfactor] using hcont

/-- The annulus-weighted embedding is inducing because it is continuous
by construction and already captures every vague test integral. -/
private theorem compactPieceWeightedEmbedding_inducing
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Topology.IsInducing
      (compactPieceWeightedEmbedding K :
        { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E) := by
  refine ⟨le_antisymm ?_ (compactPieceWeightedEmbedding_induced_le_vague K)⟩
  -- Proof comment: continuity gives one inequality, and the previous factorization lemma gives the
  -- converse inequality.
  exact continuous_iff_le_induced.mp (continuous_compactPieceWeightedEmbedding K)

/-- The annulus-weighted embedding is injective because the weighted
coordinates still determine every compactly supported test integral. -/
private theorem compactPieceWeightedEmbedding_injective
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Function.Injective
      (compactPieceWeightedEmbedding K :
        { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E) := by
  intro μ ν hcoord
  let hsep :
      IsSeparatingFamilyFor {μ : Measure E | IsRadonMeasure μ}
        (((↑) : C_c(E, ℝ) → E → ℝ) ''
          LipschitzTests.compactlySupported E) :=
    LipschitzTests.isSeparatingFamilyFor_radon_compact
  apply Subtype.ext
  exact IsSeparatingFamilyFor.eq_of_forall_integral_eq hsep μ.2 ν.2 <| by
    intro g hg _ _
    rcases hg with ⟨g0, -, rfl⟩
    rcases K.exists_superset_of_isCompact g0.hasCompactSupport.isCompact with ⟨N, hgN⟩
    have hfactor := radonVagueIntegral_factorsThroughWeightedEmbedding K g0 hgN
    have hEqVague : vagueIntegral g0 μ = vagueIntegral g0 ν := by
      have hμ :
          vagueIntegral g0 μ =
            Finset.sum (Finset.range (N + 1)) fun i ↦
              ∫ x, g0.toBoundedContinuousFunction x
                ∂((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E) :=
        congrFun hfactor μ
      have hν :
          vagueIntegral g0 ν =
            Finset.sum (Finset.range (N + 1)) fun i ↦
              ∫ x, g0.toBoundedContinuousFunction x
                ∂((compactPieceWeightedEmbedding K ν i : MeasureTheory.FiniteMeasure E) : Measure E) :=
        congrFun hfactor ν
      rw [hμ, hν]
      refine Finset.sum_congr rfl ?_
      intro i hi
      simpa using congrArg
        (fun m : MeasureTheory.FiniteMeasure E ↦
          ∫ x, g0.toBoundedContinuousFunction x ∂((m : MeasureTheory.FiniteMeasure E) : Measure E))
        (congrFun hcoord i)
    simpa [vagueIntegral_apply] using hEqVague

/-- The annulus-weighted coordinate map is an embedding for the vague
topology. This is the correct forward model; the raw compact-piece restriction map is not vague
continuous in general. -/
private theorem compactPieceWeightedEmbedding_isEmbedding
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    IsEmbedding
      (compactPieceWeightedEmbedding K :
        { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E) := by
  -- Proof comment: combine the inducing description of the topology with the separating-family
  -- injectivity argument.
  exact ⟨compactPieceWeightedEmbedding_inducing K,
    compactPieceWeightedEmbedding_injective K⟩

/-- The ambient annulus weight viewed as an `NNReal` density. -/
private def ambientWeightDensity
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) : E → NNReal :=
  fun x ↦ Real.toNNReal (annulusWeight K n x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The `NNReal` ambient annulus density agrees with the original real
weight. -/
private theorem ambientWeightDensity_coe
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ) (x : E) :
    (ambientWeightDensity K n x : ℝ) = annulusWeight K n x := by
  -- Proof comment: the annulus weight is nonnegative, so `Real.toNNReal` does not change it.
  rw [ambientWeightDensity]
  exact Real.coe_toNNReal _ (annulusWeight_nonneg K n x)

omit [BorelSpace E] in
/-- Annulus-weighting an ambient finite measure can only decrease it. -/
private theorem ambientWeightedMeasure_le
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ)
    (ν : MeasureTheory.FiniteMeasure E) :
    (ν : Measure E).withDensity (fun x ↦ (ambientWeightDensity K n x : ℝ≥0∞)) ≤
      (ν : Measure E) := by
  calc
    (ν : Measure E).withDensity (fun x ↦ (ambientWeightDensity K n x : ℝ≥0∞))
      ≤ (ν : Measure E).withDensity 1 := by
          -- Proof comment: the annulus density takes values in `[0, 1]`, so `withDensity`
          -- cannot increase the source finite measure.
          refine withDensity_mono <| Filter.Eventually.of_forall fun x ↦ ?_
          have hx : ambientWeightDensity K n x ≤ 1 := by
            simpa [ambientWeightDensity] using
              Real.toNNReal_le_toNNReal (annulusWeight_mem_Icc K n x).2
          change ((ambientWeightDensity K n x : ℝ≥0∞)) ≤ (1 : ℝ≥0∞)
          exact_mod_cast hx
    _ = (ν : Measure E) := by
          rw [withDensity_one]

omit [BorelSpace E] in
/-- Annulus-weighting an ambient finite measure stays finite. -/
private theorem isFiniteMeasure_ambientWeightedMeasure
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ)
    (ν : MeasureTheory.FiniteMeasure E) :
    IsFiniteMeasure ((ν : Measure E).withDensity
      (fun x ↦ (ambientWeightDensity K n x : ℝ≥0∞))) := by
  -- Proof comment: finiteness is inherited from the dominating source finite measure.
  exact MeasureTheory.isFiniteMeasure_of_le _
    (ambientWeightedMeasure_le K n ν)

/-- Annulus-weighting an ambient finite measure produces the corresponding
ambient weighted finite-measure coordinate. -/
private def ambientWeightedFiniteMeasure
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ)
    (ν : MeasureTheory.FiniteMeasure E) :
    MeasureTheory.FiniteMeasure E :=
  ⟨(ν : Measure E).withDensity
      (fun x ↦ (ambientWeightDensity K n x : ℝ≥0∞)),
    isFiniteMeasure_ambientWeightedMeasure K n ν⟩

/-- Integrating a bounded continuous test against an ambient weighted
finite measure rewrites to integrating the annulus-weighted test against the source measure. -/
private theorem integral_ambientWeightedFiniteMeasure_eq
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ)
    (ν : MeasureTheory.FiniteMeasure E) (g : E →ᵇ ℝ) :
    ∫ x, g x ∂((ambientWeightedFiniteMeasure K n ν : MeasureTheory.FiniteMeasure E) : Measure E) =
      ∫ x, (g • annulusWeight K n) x ∂((ν : MeasureTheory.FiniteMeasure E) : Measure E) := by
  calc
    ∫ x, g x ∂((ambientWeightedFiniteMeasure K n ν : MeasureTheory.FiniteMeasure E) : Measure E)
      = ∫ x, (ambientWeightDensity K n x : ℝ) * g x ∂((ν : Measure E)) := by
          -- Proof comment: unfold the weighted finite measure once and use the standard
          -- `withDensity` integral formula.
          rw [ambientWeightedFiniteMeasure]
          change ∫ x, g x ∂((ν : Measure E).withDensity
            (fun x ↦ (ambientWeightDensity K n x : ℝ≥0∞))) =
              ∫ x, ambientWeightDensity K n x • g x ∂(ν : Measure E)
          exact integral_withDensity_eq_integral_smul
            (f := ambientWeightDensity K n)
            (by
              unfold ambientWeightDensity
              exact (annulusWeight K n).continuous.measurable.real_toNNReal)
            (fun x : E ↦ g x)
    _ = ∫ x, (g • annulusWeight K n) x ∂((ν : MeasureTheory.FiniteMeasure E) : Measure E) := by
          -- Proof comment: after identifying `ENNReal.ofReal` with the nonnegative annulus
          -- weight, the integrand is exactly the bounded-continuous weighted test.
          refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
          change (ambientWeightDensity K n x : ℝ) * g x = (g • annulusWeight K n) x
          rw [ambientWeightDensity_coe K n x]
          simp [smul_eq_mul, mul_comm]

/-- The ambient annulus-weighting operator is continuous in the weak
topology on finite measures. -/
private theorem continuous_ambientWeightedFiniteMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) (n : ℕ) :
    Continuous
      (fun ν : MeasureTheory.FiniteMeasure E ↦ ambientWeightedFiniteMeasure K n ν) := by
  rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have hEq :
      (fun ν : MeasureTheory.FiniteMeasure E ↦
        ∫ x, g x ∂((ambientWeightedFiniteMeasure K n ν : MeasureTheory.FiniteMeasure E) : Measure E)) =
        fun ν : MeasureTheory.FiniteMeasure E ↦
          ∫ x, (g • annulusWeight K n) x ∂((ν : MeasureTheory.FiniteMeasure E) : Measure E) := by
    funext ν
    exact integral_ambientWeightedFiniteMeasure_eq K n ν g
  -- Proof comment: after the integral rewrite, continuity is the standard owner theorem for
  -- bounded-continuous finite-measure integrals.
  rw [hEq]
  simpa [CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
    (FiniteMeasure.continuous_integral_boundedContinuousFunction
      (g • annulusWeight K n).toBoundedContinuousFunction)

/-- Later ambient weighted finite measures give zero mass to earlier
compact exhaustion pieces. -/
private theorem ambientWeightedFiniteMeasure_eq_zero_on_piece
    [LocallyCompactSpace E] (K : CompactExhaustion E) (n : ℕ)
    (ν : MeasureTheory.FiniteMeasure E) {N : ℕ} (hNn : N < n) :
    ((ambientWeightedFiniteMeasure K n ν : MeasureTheory.FiniteMeasure E) : Measure E) (K N) = 0 := by
  -- Proof comment: on `K N`, the annulus weight for the later index `n` vanishes identically, so
  -- the defining `withDensity` measure evaluates to zero there.
  change
    (ν : Measure E).withDensity
      (fun x ↦ (ambientWeightDensity K n x : ℝ≥0∞)) (K N) = 0
  rw [withDensity_apply']
  refine (setLIntegral_eq_zero_iff (K.isCompact N).measurableSet ?_).2 ?_
  · simpa [ambientWeightDensity] using
      ((annulusWeight K n).continuous.measurable.real_toNNReal.coe_nnreal_ennreal)
  · exact Filter.Eventually.of_forall fun x hx ↦ by
      have hzero : annulusWeight K n x = 0 := annulusWeight_eq_zero_on_piece K hNn hx
      simp [ambientWeightDensity, hzero]

/-- The weighted embedding coordinates satisfy the finite partial-sum
compatibility equation in the ambient product of finite measures. -/
private theorem compactPieceWeightedEmbedding_coordinate_eq_partialWeightedSum
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    (μ : { μ : Measure E // IsRadonMeasure μ }) (n : ℕ) :
    compactPieceWeightedEmbedding K μ n =
      ambientWeightedFiniteMeasure K n
        ((Finset.sum (Finset.range (n + 2)) fun i ↦ compactPieceWeightedEmbedding K μ i) :
          MeasureTheory.FiniteMeasure E) := by
  refine FiniteMeasure.ext_of_forall_integral_eq ?_
  intro g
  let f : C_c(E, ℝ) := g • annulusWeight K n
  have hf : tsupport f ⊆ K (n + 1) := by
    -- Proof comment: the annulus weight already localizes the weighted test to the next compact
    -- exhaustion piece.
    simpa [f] using
      (tsupport_smul_subset_right g (annulusWeight K n)).trans
        (annulusWeight_tsupport_subset K n)
  have hInt :
      ∀ i ∈ Finset.range (n + 2),
        Integrable (fun x ↦ f.toBoundedContinuousFunction x)
          ((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E) := by
    intro i hi
    exact f.toBoundedContinuousFunction.integrable _
  calc
    ∫ x, g x ∂((compactPieceWeightedEmbedding K μ n : MeasureTheory.FiniteMeasure E) : Measure E)
      = vagueIntegral f μ := by
          simpa [compactPieceWeightedEmbedding, f] using
            (integral_compactPieceWeightedFiniteMeasure_eq K μ n g)
    _ = Finset.sum (Finset.range (n + 2)) fun i ↦
          ∫ x, f.toBoundedContinuousFunction x
            ∂((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E) := by
          exact congrFun (radonVagueIntegral_factorsThroughWeightedEmbedding K f hf) μ
    _ = ∫ x, f.toBoundedContinuousFunction x
          ∂(((Finset.sum (Finset.range (n + 2))
              (fun i ↦ compactPieceWeightedEmbedding K μ i) : MeasureTheory.FiniteMeasure E) :
            Measure E)) := by
          symm
          simpa using
            (integral_finsetSum_measure (f := fun x ↦ f.toBoundedContinuousFunction x)
              (μ := fun i ↦
                ((compactPieceWeightedEmbedding K μ i : MeasureTheory.FiniteMeasure E) : Measure E))
              (s := Finset.range (n + 2)) hInt)
    _ = ∫ x, g x
          ∂((ambientWeightedFiniteMeasure K n
              (Finset.sum (Finset.range (n + 2))
                (fun i ↦ compactPieceWeightedEmbedding K μ i) : MeasureTheory.FiniteMeasure E) :
              MeasureTheory.FiniteMeasure E) : Measure E) := by
          symm
          simpa [f, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply] using
            (integral_ambientWeightedFiniteMeasure_eq K n
              (Finset.sum (Finset.range (n + 2))
                (fun i ↦ compactPieceWeightedEmbedding K μ i) :
                MeasureTheory.FiniteMeasure E) g)

/-- A weighted ambient sequence is compatible when every coordinate is
obtained by annulus-weighting the finite partial sum of the preceding coordinates. -/
@[reducible] private def compactPieceWeightedCompatible
    [LocallyCompactSpace E] (K : CompactExhaustion E)
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure E) : Prop :=
  ∀ n, u n = ambientWeightedFiniteMeasure K n (Finset.sum (Finset.range (n + 2)) fun i ↦ u i)

/-- The compatibility relation for weighted ambient sequences defines a
closed subset of the ambient Polish product. -/
private theorem isClosed_compactPieceWeightedCompatibility
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    IsClosed {u : (n : ℕ) → MeasureTheory.FiniteMeasure E |
      compactPieceWeightedCompatible K u} := by
  have hcoord :
      ∀ n : ℕ,
        Continuous fun u : (n : ℕ) → MeasureTheory.FiniteMeasure E ↦
          ambientWeightedFiniteMeasure K n (Finset.sum (Finset.range (n + 2)) fun i ↦ u i) := by
    intro n
    have hsum :
        Continuous fun u : (n : ℕ) → MeasureTheory.FiniteMeasure E ↦
          Finset.sum (Finset.range (n + 2)) fun i ↦ u i := by
      -- Proof comment: the partial-sum map is a finite sum of product coordinate projections.
      refine continuous_finsetSum _ fun i hi ↦ ?_
      exact continuous_apply i
    exact (continuous_ambientWeightedFiniteMeasure K n).comp hsum
  rw [show {u : (n : ℕ) → MeasureTheory.FiniteMeasure E |
      compactPieceWeightedCompatible K u} =
      ⋂ n : ℕ, {u : (n : ℕ) → MeasureTheory.FiniteMeasure E |
        u n = ambientWeightedFiniteMeasure K n
          (Finset.sum (Finset.range (n + 2)) fun i ↦ u i)} by
      ext u
      simp [compactPieceWeightedCompatible]]
  refine isClosed_iInter ?_
  intro n
  -- Proof comment: each fixed coordinate equation is an equalizer of two continuous maps into the
  -- Hausdorff finite-measure space.
  exact isClosed_eq (continuous_apply n) (hcoord n)

omit [BorelSpace E] in
/-- If a compactly supported test is supported inside a measurable set of
zero mass, then its integral against that finite measure vanishes. -/
private theorem integral_eq_zero_of_tsupport_subset_measure_zero
    (ν : MeasureTheory.FiniteMeasure E) (f : C_c(E, ℝ)) {s : Set E}
    (hf : tsupport f ⊆ s) (hs : MeasurableSet s) (hν : ((ν : Measure E) s) = 0) :
    ∫ x, f x ∂((ν : MeasureTheory.FiniteMeasure E) : Measure E) = 0 := by
  have hrestrict : (ν : Measure E).restrict s = 0 := Measure.restrict_eq_zero.2 hν
  -- Proof comment: outside `s` the test already vanishes, and inside `s` the restricted measure is
  -- the zero measure.
  calc
    ∫ x, f x ∂((ν : MeasureTheory.FiniteMeasure E) : Measure E)
      = ∫ x, Set.indicator s f x ∂((ν : Measure E)) := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
          by_cases hx : x ∈ s
          · simp [hx]
          · have hfx : f x = 0 := by
              by_contra hne
              exact hx (hf (subset_tsupport f hne))
            simp [hx, hfx]
    _ = ∫ x in s, f x ∂((ν : Measure E)) := by
          rw [integral_indicator hs]
    _ = 0 := by
          rw [hrestrict]
          simp

/-- Summing the compatible ambient weighted coordinates gives the
candidate recovered measure. -/
private def compatibleWeightedRecoveryMeasure
    (u : (n : ℕ) → MeasureTheory.FiniteMeasure E) : Measure E :=
  Measure.sum fun n ↦ ((u n : MeasureTheory.FiniteMeasure E) : Measure E)

/-- Compatible weighted coordinates vanish on earlier compact pieces. -/
private theorem compactPieceWeightedCompatible_eq_zero_on_piece
    [LocallyCompactSpace E] (K : CompactExhaustion E)
    {u : (n : ℕ) → MeasureTheory.FiniteMeasure E}
    (hu : compactPieceWeightedCompatible K u) {N n : ℕ} (hNn : N < n) :
    ((u n : MeasureTheory.FiniteMeasure E) : Measure E) (K N) = 0 := by
  -- Proof comment: compatibility rewrites the coordinate to an ambient annulus-weighted finite
  -- measure, and the later annulus is already zero on the earlier piece.
  rw [hu n]
  exact ambientWeightedFiniteMeasure_eq_zero_on_piece K n
    ((Finset.sum (Finset.range (n + 2)) fun i ↦ u i) : MeasureTheory.FiniteMeasure E) hNn

/-- The recovered measure from a compatible weighted sequence is locally
finite because only finitely many coordinates meet a fixed compact exhaustion piece. -/
private theorem isLocallyFiniteMeasure_compatibleWeightedRecoveryMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    {u : (n : ℕ) → MeasureTheory.FiniteMeasure E}
    (hu : compactPieceWeightedCompatible K u) :
    IsLocallyFiniteMeasure (compatibleWeightedRecoveryMeasure u) := by
  constructor
  intro x
  rcases K.exists_mem_nhds x with ⟨N, hKN⟩
  refine ⟨K N, hKN, ?_⟩
  rw [compatibleWeightedRecoveryMeasure, Measure.sum_apply _ (K.isCompact N).measurableSet]
  have hzero :
      ∀ n ∉ Finset.range (N + 1),
        ((u n : MeasureTheory.FiniteMeasure E) : Measure E) (K N) = 0 := by
    intro n hn
    exact compactPieceWeightedCompatible_eq_zero_on_piece K hu <|
      Nat.lt_of_not_ge (by simpa [Finset.mem_range] using hn)
  rw [tsum_eq_sum hzero]
  -- Proof comment: the surviving prefix is finite, and every coordinate is already a finite
  -- measure on `E`.
  simp [measure_lt_top]

/-- The recovered measure from a compatible weighted sequence is Radon. -/
private theorem isRadonMeasure_compatibleWeightedRecoveryMeasure
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    {u : (n : ℕ) → MeasureTheory.FiniteMeasure E}
    (hu : compactPieceWeightedCompatible K u) :
    IsRadonMeasure (compatibleWeightedRecoveryMeasure u) := by
  -- Local instance justification (proof-local temporary data): the Radon owner law uses local finiteness of this particular recovered measure.
  let : IsLocallyFiniteMeasure (compatibleWeightedRecoveryMeasure u) :=
    isLocallyFiniteMeasure_compatibleWeightedRecoveryMeasure K hu
  -- Proof comment: on locally compact Polish spaces, locally finite Borel measures are Radon.
  exact IsRadonMeasure.of_owner _

/-- Every compatible weighted ambient sequence comes from a Radon measure
obtained by summing its coordinates. -/
private theorem compactPieceWeightedCompatibility_exists_preimage
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E)
    {u : (n : ℕ) → MeasureTheory.FiniteMeasure E}
    (hu : compactPieceWeightedCompatible K u) :
    ∃ μ : { μ : Measure E // IsRadonMeasure μ }, compactPieceWeightedEmbedding K μ = u := by
  let μ : { μ : Measure E // IsRadonMeasure μ } :=
    ⟨compatibleWeightedRecoveryMeasure u,
      isRadonMeasure_compatibleWeightedRecoveryMeasure K hu⟩
  refine ⟨μ, ?_⟩
  funext n
  refine FiniteMeasure.ext_of_forall_integral_eq ?_
  intro g
  let f : C_c(E, ℝ) := g • annulusWeight K n
  have hf : tsupport f ⊆ K (n + 1) := by
    -- Proof comment: the weighted test is still localized to `K (n + 1)`.
    simpa [f] using
      (tsupport_smul_subset_right g (annulusWeight K n)).trans
        (annulusWeight_tsupport_subset K n)
  -- Local instance justification (proof-local temporary data): integrability of the compactly supported test uses local finiteness of this constructed recovery measure.
  let : IsLocallyFiniteMeasure (compatibleWeightedRecoveryMeasure u) :=
    IsRadonMeasure.locallyFinite (isRadonMeasure_compatibleWeightedRecoveryMeasure K hu)
  have hfInt : Integrable f (compatibleWeightedRecoveryMeasure u) := f.integrable
  have htailZero :
      ∀ i ∉ Finset.range (n + 2),
        ∫ x, f x ∂((u i : MeasureTheory.FiniteMeasure E) : Measure E) = 0 := by
    intro i hi
    have hle : n + 2 ≤ i := Nat.le_of_not_gt fun hlt ↦ hi (Finset.mem_range.mpr hlt)
    have hNi : n + 1 < i := Nat.lt_of_succ_le hle
    have hzeroMass :
        ((u i : MeasureTheory.FiniteMeasure E) : Measure E) (K (n + 1)) = 0 :=
      compactPieceWeightedCompatible_eq_zero_on_piece K hu hNi
    -- Proof comment: once the support of `f` is contained in `K (n + 1)`, any later coordinate
    -- with zero mass on that piece contributes no integral.
    exact integral_eq_zero_of_tsupport_subset_measure_zero
      (u i) f hf (K.isCompact (n + 1)).measurableSet hzeroMass
  have hIntPrefix :
      ∀ i ∈ Finset.range (n + 2),
        Integrable (fun x ↦ f x) (((u i : MeasureTheory.FiniteMeasure E) : Measure E)) := by
    intro i hi
    exact f.integrable
  calc
    ∫ x, g x ∂((compactPieceWeightedEmbedding K μ n : MeasureTheory.FiniteMeasure E) : Measure E)
      = vagueIntegral f μ := by
          simpa [compactPieceWeightedEmbedding, f] using
            (integral_compactPieceWeightedFiniteMeasure_eq K μ n g)
    _ = ∫ x, f x ∂(compatibleWeightedRecoveryMeasure u) := by
          rfl
    _ = ∑' i, ∫ x, f x ∂((u i : MeasureTheory.FiniteMeasure E) : Measure E) := by
          rw [compatibleWeightedRecoveryMeasure, integral_sum_measure hfInt]
    _ = Finset.sum (Finset.range (n + 2)) fun i ↦
          ∫ x, f x ∂((u i : MeasureTheory.FiniteMeasure E) : Measure E) := by
          rw [tsum_eq_sum htailZero]
    _ = ∫ x, f x
          ∂(((Finset.sum (Finset.range (n + 2)) fun i ↦ u i : MeasureTheory.FiniteMeasure E) :
            Measure E)) := by
          symm
          simpa using
            (integral_finsetSum_measure
              (f := fun x ↦ f x)
              (μ := fun i ↦ (((u i : MeasureTheory.FiniteMeasure E) : Measure E)))
              (s := Finset.range (n + 2)) hIntPrefix)
    _ = ∫ x, g x
          ∂((ambientWeightedFiniteMeasure K n
              (Finset.sum (Finset.range (n + 2)) fun i ↦ u i : MeasureTheory.FiniteMeasure E) :
              MeasureTheory.FiniteMeasure E) : Measure E) := by
          symm
          simpa [f] using
            (integral_ambientWeightedFiniteMeasure_eq K n
              (Finset.sum (Finset.range (n + 2)) fun i ↦ u i : MeasureTheory.FiniteMeasure E) g)
    _ = ∫ x, g x ∂((u n : MeasureTheory.FiniteMeasure E) : Measure E) := by
          rw [hu n]

/-- The range of the weighted embedding is exactly the compatible weighted
subspace of the ambient product. -/
private theorem compactPieceWeightedEmbedding_range_eq_compatibility
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    Set.range
      (compactPieceWeightedEmbedding K :
        { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E) =
      {u : (n : ℕ) → MeasureTheory.FiniteMeasure E | compactPieceWeightedCompatible K u} := by
  ext u
  constructor
  · rintro ⟨μ, rfl⟩
    -- Proof comment: actual weighted coordinates satisfy the defining compatibility equation.
    intro n
    exact compactPieceWeightedEmbedding_coordinate_eq_partialWeightedSum K μ n
  · intro hu
    rcases compactPieceWeightedCompatibility_exists_preimage K hu with ⟨μ, hμ⟩
    exact ⟨μ, hμ⟩

/-- The annulus-weighted embedding is a closed embedding because its
range is the closed compatibility locus in the ambient weighted product. -/
private theorem compactPieceWeightedEmbedding_isClosedEmbedding
    [LocallyCompactSpace E] [PolishSpace E] (K : CompactExhaustion E) :
    IsClosedEmbedding
      (compactPieceWeightedEmbedding K :
        { μ : Measure E // IsRadonMeasure μ } → (n : ℕ) → MeasureTheory.FiniteMeasure E) := by
  refine ⟨compactPieceWeightedEmbedding_isEmbedding K, ?_⟩
  -- Proof comment: identify the range with the closed compatibility set just proved.
  rw [compactPieceWeightedEmbedding_range_eq_compatibility K]
  exact isClosed_compactPieceWeightedCompatibility K

/-- The countable product of compact-piece finite-measure spaces is
Polish. This is the ambient product needed once the final closed-embedding route is in place. -/
private theorem compactPieceRadonProduct_polish
    [LocallyCompactSpace E] [PolishSpace E]
    (K : CompactExhaustion E) :
    PolishSpace ((n : ℕ) → MeasureTheory.FiniteMeasure ↥(K n)) := by
  -- Local instance justification (proof-local temporary data): each factor uses the compactness proof of its exhaustion piece.
  let : ∀ n : ℕ, CompactSpace ↥(K n) := fun n ↦
    isCompact_iff_compactSpace.mp (K.isCompact n)
  -- Local instance justification (proof-local temporary data): the closedness of each exhaustion piece proves Polishness of the corresponding factor carrier.
  let : ∀ n : ℕ, PolishSpace ↥(K n) := fun n ↦
    (K.isCompact n).isClosed.polishSpace
  -- Proof comment: each compact exhaustion piece contributes a Polish finite-measure factor, and
  -- countable products of Polish spaces remain Polish.
  infer_instance

/-- The vague topology on Radon measures over a locally compact Polish metric Borel space
is Polish. -/
instance instPolishSpace
    [LocallyCompactSpace E] [PolishSpace E] :
    PolishSpace { μ : Measure E // IsRadonMeasure μ } := by
  -- Route correction: the raw compact-piece restriction map is not vague continuous in general, so
  -- the correct forward model is the annulus-weighted embedding into
  -- `ℕ → MeasureTheory.FiniteMeasure E`.
  let K : CompactExhaustion E := CompactExhaustion.choice E
  -- Proof comment: once the weighted embedding is upgraded from an abstract embedding to a closed
  -- embedding, Polishness transfers immediately from the ambient weighted product.
  exact (compactPieceWeightedEmbedding_isClosedEmbedding K).polishSpace

end MeasureTheory.IsRadonMeasure
