/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.MixedMonomialChart
public import ReasLib.Analysis.Analytic.MonomialNormalization.Comparison
public import ReasLib.Analysis.Analytic.MonomialNormalization.Series
public import ReasLib.Analysis.Analytic.VerticalTaylor
public import ReasLib.Analysis.Analytic.MonomialRatio
public import ReasLib.Topology.Compactness.FiberCover
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.Topology

/-!
# Local monomial normalization on mixed orthants

`exists_local_normalized_mixed_charts` gives a finite chart cover for a family
of tests analytic in finitely many monomial features and ordinary coordinates.
The images stay in the lifted orthant and cover its lift near the origin.
On each chart, every test is zero or a real-power monomial times a
nonvanishing analytic unit.

The scalar construction uses monomial comparisons to extract common factors
and studies the order on ordinary lines by a vertical Taylor expansion.
Induction on dimension and ordinary order, with recentering on orthant faces,
gives local covers that preserve the generalized coordinate factors. Refining
compact subsets of chart domains one test at a time preserves the
factorizations already obtained.
-/

public section

open scoped BigOperators Topology

open ReasLib

namespace GeneralizedSemianalytic

/-- A constant real germ has infinite analytic order if it is zero and order zero otherwise. -/
private lemma analyticOrderAt_real_const (c z : ℝ) :
    analyticOrderAt (fun _ : ℝ ↦ c) z = if c = 0 then ⊤ else 0 := by
  by_cases hc : c = 0
  · exact (analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall fun _ ↦ hc)).trans (ite_eq_left hc).symm
  · exact (analyticOrderAt_eq_zero.mpr (.inr hc)).trans (ite_eq_right hc).symm

/-- A physical chart cover at a point factors the scalar and all generalized
coordinates without increasing dimension, inside the prescribed neighborhood `U`.
The images of compact subsets of the chart domains cover a relative neighborhood. -/
private def HasPhysicalChartCoverAt {n k : ℕ} (test : MixedAxes (Fin n) (Fin k) → ℝ)
    (center : MixedAxes (Fin n) (Fin k))
    (U : Set (MixedAxes (Fin n) (Fin k))) : Prop :=
  ∃ V : Set (MixedAxes (Fin n) (Fin k)), IsOpen V ∧ center ∈ V ∧
    ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin n) (Fin k)))
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
    (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
      Nonempty (MixedFeatureFactor (chart j) test) ∧
      (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart j) (fun z ↦ z.1 i))) ∧
      (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k ∧
      (chart j).eval '' (chart j).domain ⊆ U ∩ {x | 0 ≤ x.1}) ∧
    ∀ x ∈ V, 0 ≤ x.1 → ∃ j, x ∈ (chart j).eval '' core j

/-- A physical chart cover centered at the mixed origin. -/
private abbrev HasPhysicalChartCover {n k : ℕ} (test : MixedAxes (Fin n) (Fin k) → ℝ)
    (U : Set (MixedAxes (Fin n) (Fin k))) : Prop := HasPhysicalChartCoverAt test 0 U

/-- At any center, a physical zero germ or unit is
normalized by a restriction of the identity on the mixed orthant. -/
private lemma existsZeroUnitPhysicalChart {n k : ℕ} {α : Type*} [Fintype α]
    (powers : α → Fin n → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    (test : MixedAxes α (Fin k) → ℝ) {center : MixedAxes (Fin n) (Fin k)}
    (hTest : AnalyticAt ℝ test (monomialFeatureLift powers center))
    {U : Set (MixedAxes (Fin n) (Fin k))} (hU : U ∈ 𝓝 center)
    (hGerm : test (monomialFeatureLift powers center) ≠ 0 ∨
      ∀ᶠ x in 𝓝 center, 0 ≤ x.1 → test (monomialFeatureLift powers x) = 0) :
    HasPhysicalChartCoverAt (test ∘ monomialFeatureLift powers) center U := by
  classical
  -- Append the coordinate rows so the same lift reads both the scalar and the identity.
  let e := Fintype.equivFin (α ⊕ Fin n)
  let axis (i j : Fin n) : ℝ := if j = i then 1 else 0
  let rows (b : Fin (Fintype.card (α ⊕ Fin n))) (j : Fin n) :=
    Sum.elim powers axis (e.symm b) j
  have hRows (b j) : 0 ≤ rows b j := by
    unfold rows
    cases e.symm b with
    | inl a => exact hPowers a j
    | inr i =>
      simp only [Sum.elim_inr, axis]
      split
      · exact zero_le_one
      · exact le_rfl
  let read (z : MixedAxes (Fin (Fintype.card (α ⊕ Fin n))) (Fin k)) : MixedAxes α (Fin k) :=
    (fun a ↦ z.1 (e (.inl a)), z.2)
  let coords (z : MixedAxes (Fin (Fintype.card (α ⊕ Fin n))) (Fin k)) : MixedAxes (Fin n) (Fin k) :=
    (fun i ↦ z.1 (e (.inr i)), z.2)
  have hRead (z) : AnalyticAt ℝ read z :=
    (AnalyticAt.pi fun a ↦ analyticAt_mixedFeatureProjection (e (.inl a)) z).prod analyticAt_snd
  have hCoords (z) : AnalyticAt ℝ coords z :=
    (AnalyticAt.pi fun i ↦ analyticAt_mixedFeatureProjection (e (.inr i)) z).prod analyticAt_snd
  have hReadEval (x) : read (monomialFeatureLift rows x) = monomialFeatureLift powers x := by
    refine Prod.ext (funext fun a ↦ ?_) rfl
    simp only [read, rows, monomialFeatureLift, Equiv.symm_apply_apply, Sum.elim_inl]
  have hAxisEval (x : MixedAxes (Fin n) (Fin k)) (i : Fin n) :
      (∏ j, x.1 j ^ axis i j) = x.1 i := by
    exact (monomialFeatureLift_axis (fun _ ↦ 1) x i).trans (Real.rpow_one _)
  have hCoordsEval (x) : coords (monomialFeatureLift rows x) = x := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    calc
      _ = (monomialFeatureLift axis x).1 i := by
        simp only [coords, rows, monomialFeatureLift, Equiv.symm_apply_apply, Sum.elim_inr]
      _ = x.1 i := hAxisEval x i
  let scalar := test ∘ read
  let z₀ := monomialFeatureLift rows center
  have hScalar : AnalyticAt ℝ scalar z₀ := hTest.comp_of_eq (hRead z₀) (hReadEval center)
  let zeroGerm := test (monomialFeatureLift powers center) = 0
  let W := {z | AnalyticAt ℝ scalar z} ∩ (if zeroGerm then Set.univ else {z | scalar z ≠ 0})
  have hW : IsOpen W := by
    by_cases hz : zeroGerm
    · simpa only [W, ite_eq_left hz, Set.inter_univ] using isOpen_analyticAt ℝ scalar
    · suffices h : IsOpen ({z | AnalyticAt ℝ scalar z} ∩ {z | scalar z ≠ 0}) by
        simpa only [W, ite_eq_right hz] using h
      rw [isOpen_iff_mem_nhds]
      intro z hzW
      exact Filter.inter_mem ((isOpen_analyticAt ℝ scalar).mem_nhds hzW.1)
        (hzW.1.continuousAt (isOpen_ne.mem_nhds hzW.2))
  have hW₀ : z₀ ∈ W := by
    refine ⟨hScalar, ?_⟩
    by_cases hz : zeroGerm
    · simp only [ite_eq_left hz, Set.mem_univ]
    · simpa only [ite_eq_right hz, Set.mem_ofPred_eq, scalar, Function.comp_apply, z₀, hReadEval]
        using hz
  have hZero : ∀ᶠ x in 𝓝 center,
      zeroGerm → 0 ≤ x.1 → test (monomialFeatureLift powers x) = 0 := by
    obtain hNe | hVan := hGerm
    · exact Filter.Eventually.of_forall fun _ hz ↦ (hNe hz).elim
    · exact hVan.mono fun _ hx _ ↦ hx
  -- Choose the compact enclosure inside the validity and nonvanishing neighborhoods.
  have hPre : monomialFeatureLift rows ⁻¹' W ∈ 𝓝 center :=
    (continuous_monomialFeatureLift hRows).continuousAt (hW.mem_nhds hW₀)
  have hNear : (monomialFeatureLift rows ⁻¹' W ∩ U) ∩
      {x | zeroGerm → 0 ≤ x.1 → test (monomialFeatureLift powers x) = 0} ∈ 𝓝 center :=
    Filter.inter_mem (Filter.inter_mem hPre hU) hZero
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let V := Metric.ball center (r / 2)
  let K := Metric.closedBall center (r / 2) ∩ {x | 0 ≤ x.1}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hIn (x) (hx : x ∈ K) : monomialFeatureLift rows x ∈ W ∧ x ∈ U ∧
      (zeroGerm → 0 ≤ x.1 → test (monomialFeatureLift powers x) = 0) := by
    have hm := hBall (Metric.closedBall_subset_ball (half_lt_self hr) hx.1)
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have hDomK : V ∩ {x | 0 ≤ x.1} ⊆ K := fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  let C : MixedFeatureChart (MixedAxes (Fin n) (Fin k)) :=
    { generalizedDim := n
      ordinaryDim := k
      featureCount := Fintype.card (α ⊕ Fin n)
      powers := rows
      powers_nonneg := hRows
      openDomain := V
      isOpen_openDomain := Metric.isOpen_ball
      enclosure := K
      isCompact_enclosure := hK
      enclosure_nonneg := fun _ hx ↦ hx.2
      domain_subset := hDomK
      featureOpen := W
      isOpen_featureOpen := hW
      mapsTo_featureOpen := fun x hx ↦ (hIn x hx).1
      coordinates := coords
      analytic_coordinates := fun z _ ↦ hCoords z }
  have hEval (x) : C.eval x = x := hCoordsEval x
  have hCoordinates (x) : C.coordinates (monomialFeatureLift C.powers x) = x := hEval x
  have hFact : Nonempty (MixedFeatureFactor C (test ∘ monomialFeatureLift powers)) := by
    by_cases hz : zeroGerm
    · refine ⟨⟨true, 0, fun _ ↦ le_rfl, fun _ ↦ 1, fun _ _ ↦ analyticAt_const,
        fun _ _ ↦ one_ne_zero, ?_⟩⟩
      intro x hx
      rw [hCoordinates]
      exact (hIn x (hDomK hx)).2.2 hz hx.2
    · refine ⟨⟨false, 0, fun _ ↦ le_rfl, scalar, fun z hzW ↦ hzW.1, ?_, ?_⟩⟩
      · intro x hx
        have hw : monomialFeatureLift rows x ∈ W := (hIn x hx).1
        simpa only [ite_eq_right hz, Set.mem_ofPred_eq] using hw.2
      · intro x _
        rw [hCoordinates]
        suffices he : test (monomialFeatureLift powers x) = scalar (monomialFeatureLift rows x) by
          simpa only [Bool.false_eq_true, ite_false, Pi.zero_apply, Real.rpow_zero,
            Finset.prod_const_one, mul_one, Function.comp_apply] using he
        exact congrArg test (hReadEval x).symm
  -- A smaller closed ball gives a compact core strictly inside the chart domain.
  let W₀ := Metric.ball center ((r / 2) / 2)
  let K₀ := Metric.closedBall center ((r / 2) / 2) ∩ {x | 0 ≤ x.1}
  have hK₀ : IsCompact K₀ := (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hInner : K₀ ⊆ C.domain := fun _ hx ↦
    ⟨Metric.closedBall_subset_ball (half_lt_self (half_pos hr)) hx.1, hx.2⟩
  refine ⟨W₀, Metric.isOpen_ball, Metric.mem_ball_self (half_pos (half_pos hr)),
    1, fun _ ↦ C, fun _ ↦ K₀, ?_, ?_⟩
  · intro j
    refine ⟨hK₀, hInner, hFact, ?_, le_rfl, ?_⟩
    · -- Each coordinate carries the corresponding degree-one monomial.
      intro i
      refine ⟨⟨false, axis i, ?_, fun _ ↦ 1, fun _ _ ↦ analyticAt_const, fun _ _ ↦ one_ne_zero, ?_⟩⟩
      · intro j
        by_cases hij : j = i
        · simp only [axis, ite_eq_left hij, zero_le_one]
        · simp only [axis, ite_eq_right hij, le_refl]
      · intro x _
        rw [hCoordinates]
        simpa only [Bool.false_eq_true, ite_false, one_mul] using (hAxisEval x i).symm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hEval]
      exact ⟨(hIn x (hDomK hx)).2.1, hx.2⟩
  · intro x hx hxPos
    exact ⟨0, x, ⟨Metric.ball_subset_closedBall hx, hxPos⟩, hEval x⟩

/-- The part of a recentered monomial contributed by the
positive generalized axes depends only on their shifted ordinary coordinates. -/
private noncomputable def shiftedMonomialUnit {η α κ : Type*} [Fintype η]
    (slot : η → κ) (positive weight : η → ℝ) (z : MixedAxes α κ) : ℝ :=
  ∏ i, (positive i + z.2 (slot i)) ^ weight i

/-- The shifted monomial is analytic wherever all of its
shifted coordinates are positive. -/
private lemma analyticAtShiftedMonomialUnit {η α κ : Type*}
    [Fintype η] [Fintype α] [Fintype κ] (slot : η → κ) (positive weight : η → ℝ)
    {z : MixedAxes α κ} (hPos : ∀ i, 0 < positive i + z.2 (slot i)) :
    AnalyticAt ℝ (shiftedMonomialUnit slot positive weight) z := by
  -- Each power is analytic at the positive value of its affine coordinate.
  refine Finset.analyticAt_fun_prod _ fun i _ ↦ ?_
  have hShift : AnalyticAt ℝ (fun w : MixedAxes α κ ↦ positive i + w.2 (slot i)) z :=
    analyticAt_const.add
      (((ContinuousLinearMap.proj (slot i) : (κ → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd)
  exact AnalyticAt.rpow_const_of_pos hShift (hPos i) (weight i)

/-- A monomial splits into the retained monomial and the
shifted factor on the positive axes, including on the zero-scale boundary. -/
private lemma recenteredMonomial_eq {ι η α κ : Type*} [Fintype ι] [Fintype η]
    (slot : η → κ) (positive : η → ℝ) (weight : ι ⊕ η → ℝ) (powers : α → ι → ℝ)
    (x : MixedAxes ι κ) :
    (∏ i, Sum.elim x.1 (fun j ↦ positive j + x.2 (slot j)) i ^ weight i) =
      shiftedMonomialUnit slot positive (fun j ↦ weight (.inr j)) (monomialFeatureLift powers x) *
        ∏ j, x.1 j ^ weight (.inl j) := by
  -- Splitting the finite product requires no division by the vanishing monomial.
  rw [Fintype.prod_sum_type, mul_comm]
  rfl

/-- At a positive face, the shifted factor is analytic,
and on an ordinary line fixing the shift coordinates it is a positive constant. -/
private lemma shiftedMonomialUnit_spec {n k : ℕ} {η α : Type*} [Fintype η] [Fintype α]
    (slot : η → Fin k) (positive weight : η → ℝ) (hPos : ∀ i, 0 < positive i)
    (powers : α → Fin n → ℝ) (direction : Fin k → ℝ) (hFixed : ∀ i, direction (slot i) = 0) :
    AnalyticAt ℝ (shiftedMonomialUnit slot positive weight) (monomialFeatureLift powers 0) ∧
    0 < ∏ i, (positive i) ^ weight i ∧
    ∀ t : ℝ, shiftedMonomialUnit slot positive weight
      (monomialFeatureLift powers (mixedOrdinaryLine direction t)) = ∏ i, (positive i) ^ weight i := by
  refine ⟨?_, Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hPos i) _, ?_⟩
  · -- The physical origin has zero increments even if some feature values are one.
    refine analyticAtShiftedMonomialUnit slot positive weight fun i ↦ ?_
    simpa only [monomialFeatureLift, Prod.snd_zero, Pi.zero_apply, add_zero] using hPos i
  · intro t
    simp only [shiftedMonomialUnit, monomialFeatureLift, mixedOrdinaryLine, Pi.smul_apply,
      hFixed, smul_zero, add_zero]

/-- Restricting exponents to the zero coordinates of a face
realizes the old feature lift by an analytic map of the new independent features. -/
private lemma existsAnalyticFaceFeatureMap {ι η α κ κ₀ : Type*}
    [Fintype ι] [Fintype η] [Fintype α] [Fintype κ] [Fintype κ₀]
    (promoted : η → κ) (ordinary : κ₀ → κ) (positive : η → ℝ) (center : κ₀ → ℝ)
    (exponents : α → ι ⊕ η → ℝ) :
    ∃ read : MixedAxes α κ → MixedAxes α κ₀,
      (∀ z, (∀ i, 0 < positive i + z.2 (promoted i)) → AnalyticAt ℝ read z) ∧
      ∀ x : MixedAxes ι κ,
        read (monomialFeatureLift (fun a i ↦ exponents a (.inl i)) x) =
          monomialFeatureLift exponents
            (Sum.elim x.1 (fun i ↦ positive i + x.2 (promoted i)),
              fun j ↦ center j + x.2 (ordinary j)) := by
  let retained (a : α) (z : MixedAxes α κ) := z.1 a
  let extra (a : α) := shiftedMonomialUnit (α := α) promoted positive (fun i ↦ exponents a (.inr i))
  let shift (j : κ₀) (z : MixedAxes α κ) := center j + z.2 (ordinary j)
  refine ⟨fun z ↦ (fun a ↦ extra a z * retained a z, fun j ↦ shift j z), ?_, ?_⟩
  · -- Only the promoted coordinates require positivity, not the retained monomials.
    intro z hz
    refine (AnalyticAt.pi fun a ↦ ?_).prod (AnalyticAt.pi fun j ↦ ?_)
    · exact (analyticAtShiftedMonomialUnit promoted positive _ hz).mul
        (analyticAt_mixedFeatureProjection a z)
    · exact analyticAt_const.add
        (((ContinuousLinearMap.proj (ordinary j) : (κ → ℝ) →L[ℝ] ℝ).analyticAt _).comp
          analyticAt_snd)
  · intro x
    refine Prod.ext (funext fun a ↦ ?_) rfl
    exact (recenteredMonomial_eq promoted positive (exponents a)
      (fun b i ↦ exponents b (.inl i)) x).symm

/-- An analytic feature formula restricts to an analytic germ
on an ordinary physical line. -/
private lemma analyticAtMixedOrdinaryLine {n k : ℕ} {α : Type*} [Fintype α]
    {powers : α → Fin n → ℝ} {test : MixedAxes α (Fin k) → ℝ}
    (hTest : AnalyticAt ℝ test (monomialFeatureLift powers 0)) (direction : Fin k → ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ test (monomialFeatureLift powers (mixedOrdinaryLine direction t))) 0 := by
  -- The generalized feature tuple is constant on the entire line.
  let center : MixedAxes α (Fin k) := monomialFeatureLift powers 0
  have hLine : AnalyticAt ℝ (fun t : ℝ ↦ (center.1, t • direction)) 0 :=
    analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
  have hCenter : (center.1, (0 : ℝ) • direction) = center :=
    Prod.ext rfl (zero_smul ℝ direction)
  exact hTest.comp_of_eq hLine hCenter

/-- A feature germ of order zero on an ordinary physical
line has a physical chart cover preserving the coordinate factors. -/
private lemma existsOrderZeroPhysicalChart {n k : ℕ} {α : Type*} [Fintype α]
    (powers : α → Fin n → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    (test : MixedAxes α (Fin k) → ℝ)
    (hTest : AnalyticAt ℝ test (monomialFeatureLift powers 0)) (direction : Fin k → ℝ)
    (hOrder : analyticOrderAt
      (fun t : ℝ ↦ test (monomialFeatureLift powers (mixedOrdinaryLine direction t))) 0 = 0)
    {U : Set (MixedAxes (Fin n) (Fin k))} (hU : U ∈ 𝓝 0) :
    HasPhysicalChartCover (test ∘ monomialFeatureLift powers) U := by
  -- Analyticity excludes the nonanalytic branch of the order-zero criterion.
  have hNe := (analyticAtMixedOrdinaryLine hTest direction).analyticOrderAt_eq_zero.mp hOrder
  have hAtZero : (mixedOrdinaryLine direction 0 : MixedAxes (Fin n) (Fin k)) = 0 :=
    Prod.ext rfl (zero_smul ℝ direction)
  exact existsZeroUnitPhysicalChart powers hPowers test hTest hU
    (.inl (fun he ↦ hNe ((congrArg (test ∘ monomialFeatureLift powers) hAtZero).trans he)))

/-- At a prepared bounded-ratio center, a smaller-order
physical normalizer covers the image of a relative patch and factors both the
modified test and the inherited factors in the child's physical dimension. -/
private lemma MixedFeatureChart.existsRecenteredRatioPatch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    {α : Type*} [Fintype α] (powers : α → Fin parent.generalizedDim → ℝ)
    (hPowers : ∀ a j, 0 ≤ powers a j)
    (residual positivePart : MixedAxes α (Fin parent.ordinaryDim) → ℝ)
    (hResidual : AnalyticAt ℝ residual (monomialFeatureLift powers 0))
    (hPositivePart : AnalyticAt ℝ positivePart (monomialFeatureLift powers 0))
    (direction : Fin parent.ordinaryDim → ℝ) {a : ℝ} (ha : a ≠ 0)
    (hConstant : ∀ᶠ t : ℝ in 𝓝 0,
      positivePart (monomialFeatureLift powers (mixedOrdinaryLine direction t)) = a)
    {d r : ℕ} (hr : r < d)
    (hOrder : analyticOrderAt
      (fun t : ℝ ↦ residual (monomialFeatureLift powers (mixedOrdinaryLine direction t))) 0 =
        (r : ℕ∞))
    (test : E → ℝ) (weight : Fin parent.generalizedDim → ℝ) (hWeight : 0 ≤ weight)
    (hScale : ∀ y ∈ parent.domain, test (parent.eval y) =
      (residual * positivePart) (monomialFeatureLift powers y) * ∏ i, y.1 i ^ weight i)
    {inherited : Set (E → ℝ)} (hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g))
    (normalize : ∀ (g : MixedAxes α (Fin parent.ordinaryDim) → ℝ),
      AnalyticAt ℝ g (monomialFeatureLift powers 0) → ∀ j : ℕ, 0 < j → j < d →
      analyticOrderAt (fun t : ℝ ↦ g (monomialFeatureLift powers (mixedOrdinaryLine direction t))) 0 =
        (j : ℕ∞) → HasPhysicalChartCover (g ∘ monomialFeatureLift powers) Set.univ) :
    0 ∈ parent.domain →
    ∃ V : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)),
      IsOpen V ∧ 0 ∈ V ∧ ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart E)
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        Nonempty (MixedFeatureFactor (chart j) test) ∧
        (∀ g ∈ inherited, Nonempty (MixedFeatureFactor (chart j) g)) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ parent.generalizedDim + parent.ordinaryDim ∧
        (chart j).eval '' (chart j).domain ⊆ parent.eval '' parent.domain) ∧
      ∀ z ∈ parent.eval '' (V ∩ parent.domain), ∃ j, z ∈ (chart j).eval '' core j := by
  classical
  intro hOrigin
  -- Absorbing the positive shifted scale changes the slice by a nonzero constant germ.
  have hEq : (fun t : ℝ ↦ (residual * positivePart)
      (monomialFeatureLift powers (mixedOrdinaryLine direction t))) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ residual (monomialFeatureLift powers (mixedOrdinaryLine direction t)) * a) :=
    hConstant.mono fun t ht ↦
      congrArg (fun b ↦ residual (monomialFeatureLift powers (mixedOrdinaryLine direction t)) * b) ht
  have hRegular : analyticOrderAt (fun t : ℝ ↦ (residual * positivePart)
      (monomialFeatureLift powers (mixedOrdinaryLine direction t))) 0 = (r : ℕ∞) := by
    rw [analyticOrderAt_congr hEq]
    change analyticOrderAt ((fun t : ℝ ↦ residual (monomialFeatureLift powers
      (mixedOrdinaryLine direction t))) * (fun _ : ℝ ↦ a)) 0 = _
    rw [analyticOrderAt_mul (analyticAtMixedOrdinaryLine hResidual direction) analyticAt_const,
      analyticOrderAt_real_const, ite_eq_right ha, add_zero, hOrder]
  have hPhysical : HasPhysicalChartCover ((residual * positivePart) ∘ monomialFeatureLift powers)
      Set.univ := by
    -- A nonroot needs only the identity chart; only positive order invokes recursion.
    cases r with
    | zero =>
      exact existsOrderZeroPhysicalChart powers hPowers _ (hResidual.mul hPositivePart)
        direction hRegular Filter.univ_mem
    | succ j =>
      exact normalize (residual * positivePart) (hResidual.mul hPositivePart) _
        (Nat.zero_lt_succ j) hr hRegular
  obtain ⟨V, hV, hV₀, count, children, core, hChildren, hCover⟩ := hPhysical
  -- Intersect each child core with the preimage of a closed patch inside both open domains.
  have hNear := (hV.inter parent.isOpen_openDomain).mem_nhds (⟨hV₀, hOrigin.1⟩ : 0 ∈ V ∩ parent.openDomain)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let patch := Metric.closedBall (0 : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))
    (r / 2) ∩ {y | 0 ≤ y.1}
  have hClosed : IsClosed patch := Metric.isClosed_closedBall.inter (isClosed_Ici.preimage continuous_fst)
  have hPatch (y) (hy : y ∈ patch) : y ∈ V ∧ y ∈ parent.domain := by
    have hIn := hBall (Metric.closedBall_subset_ball (half_lt_self hr) hy.1)
    exact ⟨hIn.1, hIn.2, hy.2⟩
  obtain ⟨chart, postCore, hPost, hPostCover⟩ := parent.exists_scaled_image_core_cover test
    ((residual * positivePart) ∘ monomialFeatureLift powers) weight hWeight hScale hClosed
    (fun y hy ↦ (hPatch y hy).2) children core (fun j ↦ ⟨(hChildren j).1, (hChildren j).2.1⟩)
    (fun y hy ↦ hCover y (hPatch y hy).1 hy.2)
    (fun j ↦ ⟨(hChildren j).2.2.1, (hChildren j).2.2.2.1⟩)
    (fun j x hx ↦ ((hChildren j).2.2.2.2.2 (Set.mem_image_of_mem _ hx)).2) hInherited
  refine ⟨Metric.ball 0 (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    count, chart, postCore, ?_, ?_⟩
  · intro j
    obtain ⟨hK, hDom, _, hg, ho, ht, hKeep, hImage⟩ := hPost j
    refine ⟨hK, hDom, ht, hKeep, ?_, hImage⟩
    rw [hg, ho]
    exact (hChildren j).2.2.2.2.1
  · rintro z ⟨y, hy, rfl⟩
    exact hPostCover _ ⟨y, ⟨Metric.ball_subset_closedBall hy.1, hy.2.2⟩, rfl⟩

/-- Face recentering retains the zero axes and translates
the promoted and ordinary axes, including the signed ratio. -/
private def recenterRatioFace {ι η κ : Type*} {n k : ℕ} (keep : ι → Fin n)
    (slot : η ⊕ Option κ → Fin k) (positive : η → ℝ) (center : Option κ → ℝ)
    (x : MixedAxes (Fin n) (Fin k)) : MixedAxes (ι ⊕ η) (Option κ) :=
  (Sum.elim (fun i ↦ x.1 (keep i)) (fun i ↦ positive i + x.2 (slot (.inl i))),
    fun j ↦ center j + x.2 (slot (.inr j)))

/-- The ratio modification multiplies the signed ratio
by the balancing monomial and leaves the base parameters unchanged. -/
private noncomputable def ratioModification {ι κ : Type*} [Fintype ι] (weight : ι → ℝ)
    (y : MixedAxes ι (Option κ)) : MixedAxes ι κ × ℝ :=
  ((y.1, fun j ↦ y.2 (some j)), (∏ i, y.1 i ^ weight i) * y.2 none)

/-- The affine recentering maps small relative orthant
patches onto relative neighborhoods of the old ratio center. -/
private lemma recenterRatioFace_relativeCover {ι η κ : Type*}
    {n k : ℕ} (keep : ι ≃ Fin n) (slot : η ⊕ Option κ ≃ Fin k)
    (positive : η → ℝ) (center : Option κ → ℝ)
    {V : Set (MixedAxes (Fin n) (Fin k))} (hV : IsOpen V) (hV₀ : 0 ∈ V) :
    ∃ W : Set (MixedAxes (ι ⊕ η) (Option κ)), IsOpen W ∧
      (Sum.elim (0 : ι → ℝ) positive, center) ∈ W ∧
      W ∩ {y | 0 ≤ y.1} ⊆ recenterRatioFace keep slot positive center '' (V ∩ {x | 0 ≤ x.1}) := by
  let back (y : MixedAxes (ι ⊕ η) (Option κ)) : MixedAxes (Fin n) (Fin k) :=
    (fun i ↦ y.1 (.inl (keep.symm i)), fun j ↦ Sum.elim
      (fun i ↦ y.1 (.inr i) - positive i) (fun i ↦ y.2 i - center i) (slot.symm j))
  have hBack : Continuous back := by
    refine (continuous_pi fun i ↦ (continuous_apply _).comp continuous_fst).prodMk ?_
    refine continuous_pi fun j ↦ ?_
    cases slot.symm j with
    | inl i => exact ((continuous_apply _).comp continuous_fst).sub continuous_const
    | inr i => exact ((continuous_apply _).comp continuous_snd).sub continuous_const
  have hAtCenter : back (Sum.elim (0 : ι → ℝ) positive, center) = 0 := by
    refine Prod.ext rfl (funext fun j ↦ ?_)
    dsimp only [back, Prod.snd_zero]
    cases slot.symm j with
    | inl i => exact sub_self _
    | inr i => exact sub_self _
  have hCenterMem : back (Sum.elim (0 : ι → ℝ) positive, center) ∈ V := by rwa [hAtCenter]
  refine ⟨back ⁻¹' V, hV.preimage hBack, hCenterMem, ?_⟩
  -- The inverse uses the old retained values, so it preserves their inequalities.
  rintro y ⟨hyV, hyPos⟩
  refine ⟨back y, ⟨hyV, fun i ↦ hyPos (.inl (keep.symm i))⟩, Prod.ext (funext ?_) (funext ?_)⟩
  · intro j
    cases j with
    | inl i => simp only [recenterRatioFace, Sum.elim_inl, back, keep.symm_apply_apply]
    | inr i =>
      simp only [recenterRatioFace, Sum.elim_inr, back, slot.symm_apply_apply]
      exact (add_comm _ _).trans (sub_add_cancel (y.1 (.inr i)) (positive i))
  · intro j
    simp only [recenterRatioFace, back, slot.symm_apply_apply, Sum.elim_inr]
    rw [add_comm, sub_add_cancel]

/-- A face-recentered ratio modification is a mixed
chart, with a monomial factor for every old generalized coordinate. -/
private lemma MixedFeatureChart.existsFaceRecenteredRatioParent {η κ : Type*}
    [Fintype η] [Fintype κ] (n : ℕ) (positive : η → ℝ) (hPositive : ∀ i, 0 < positive i)
    (center : Option κ → ℝ) (weight : Fin n ⊕ η → ℝ) (hWeight : 0 ≤ weight)
    {U : Set (MixedAxes (Fin n ⊕ η) (Option κ))}
    (hU : U ∈ 𝓝 (Sum.elim (0 : Fin n → ℝ) positive, center)) :
    ∃ (parent : MixedFeatureChart (MixedAxes (Fin n ⊕ η) κ × ℝ))
      (keep : Fin n ≃ Fin parent.generalizedDim) (slot : η ⊕ Option κ ≃ Fin parent.ordinaryDim),
      0 ∈ parent.domain ∧
      Set.MapsTo (recenterRatioFace keep slot positive center) parent.domain (U ∩ {y | 0 ≤ y.1}) ∧
      (∀ x, parent.eval x = ratioModification weight (recenterRatioFace keep slot positive center x)) ∧
      ∀ i : Fin n ⊕ η, Nonempty (MixedFeatureFactor parent (fun z ↦ z.1.1 i)) := by
  classical
  let k := Fintype.card (η ⊕ Option κ)
  let slot : η ⊕ Option κ ≃ Fin k := Fintype.equivFin _
  let keep := Equiv.refl (Fin n)
  let shift := recenterRatioFace keep slot positive center
  let axis (i j : Fin n) : ℝ := if j = i then 1 else 0
  let rows : Fin (n + 1) → Fin n → ℝ :=
    fun a ↦ (finSuccEquiv n a).elim (fun j ↦ weight (.inl j)) axis
  have hAxis (i j : Fin n) : 0 ≤ axis i j := by
    dsimp only [axis]
    split
    · exact zero_le_one
    · exact le_rfl
  have hRows (a j) : 0 ≤ rows a j := by
    dsimp only [rows]
    cases finSuccEquiv n a with
    | none => exact hWeight (.inl j)
    | some i => exact hAxis i j
  let readAxis (i : Fin n) (z : MixedAxes (Fin (n + 1)) (Fin k)) :=
    z.1 ((finSuccEquiv n).symm (some i))
  let promoted (i : η) := slot (.inl i)
  let affine (j : Option κ) (z : MixedAxes (Fin (n + 1)) (Fin k)) := center j + z.2 (slot (.inr j))
  let liftScale (z : MixedAxes (Fin (n + 1)) (Fin k)) :=
    shiftedMonomialUnit promoted positive (fun i ↦ weight (.inr i)) z *
      z.1 ((finSuccEquiv n).symm none)
  let coords (z : MixedAxes (Fin (n + 1)) (Fin k)) : MixedAxes (Fin n ⊕ η) κ × ℝ :=
    ((Sum.elim (fun i ↦ readAxis i z) (fun i ↦ positive i + z.2 (promoted i)),
      fun j ↦ affine (some j) z), liftScale z * affine none z)
  -- Choose the radius in physical space, and use positivity alone in feature space.
  let good (p : Fin k → ℝ) := ∀ i, 0 < positive i + p (promoted i)
  have hGood : IsOpen {p | good p} := by
    have hOpen (i : η) : IsOpen {p : Fin k → ℝ | 0 < positive i + p (promoted i)} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_apply _))
    have hSet : {p | good p} = ⋂ i, {p | 0 < positive i + p (promoted i)} := by
      ext p
      constructor
      · intro hp
        exact Set.mem_iInter.mpr fun i ↦ hp i
      · intro hp i
        exact Set.mem_iInter.mp hp i
    rw [hSet]
    exact isOpen_iInter_of_finite hOpen
  have hShift : Continuous shift := by
    refine (continuous_pi fun i ↦ ?_).prodMk (continuous_pi fun j ↦ ?_)
    · cases i with
      | inl i => exact (continuous_apply i).comp continuous_fst
      | inr i => exact continuous_const.add ((continuous_apply _).comp continuous_snd)
    · exact continuous_const.add ((continuous_apply _).comp continuous_snd)
  have hOrigin : shift 0 = (Sum.elim (0 : Fin n → ℝ) positive, center) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · cases i with
      | inl i => rfl
      | inr i => simp only [shift, recenterRatioFace, Sum.elim_inr, Prod.snd_zero, Pi.zero_apply, add_zero]
    · simp only [shift, recenterRatioFace, Prod.snd_zero, Pi.zero_apply, add_zero]
  have hNear : shift ⁻¹' U ∩ {x | good x.2} ∈ 𝓝 0 := by
    have hAt : U ∈ 𝓝 (shift 0) := by rwa [hOrigin]
    refine Filter.inter_mem (hShift.continuousAt hAt) ?_
    exact (hGood.preimage continuous_snd).mem_nhds
      (fun i ↦ (add_zero (positive i)).symm ▸ hPositive i)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let O : Set (MixedAxes (Fin n) (Fin k)) := Metric.ball 0 (r / 2)
  let K : Set (MixedAxes (Fin n) (Fin k)) := Metric.closedBall 0 (r / 2) ∩ {x | 0 ≤ x.1}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hKValid (x) (hx : x ∈ K) : shift x ∈ U ∧ good x.2 :=
    hBall (Metric.closedBall_subset_ball (half_lt_self hr) hx.1)
  let W : Set (MixedAxes (Fin (n + 1)) (Fin k)) := {z | good z.2}
  have hAffine {z : MixedAxes (Fin (n + 1)) (Fin k)} (c : ℝ) (j : Fin k) :
      AnalyticAt ℝ (fun u : MixedAxes (Fin (n + 1)) (Fin k) ↦ c + u.2 j) z :=
    analyticAt_const.add (((ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      analyticAt_snd)
  have hCoords : AnalyticOnNhd ℝ coords W := by
    intro z hz
    refine ((AnalyticAt.pi fun i ↦ ?_).prod (AnalyticAt.pi fun j ↦ hAffine (center (some j)) _)).prod ?_
    · cases i with
      | inl i => exact analyticAt_mixedFeatureProjection ((finSuccEquiv n).symm (some i)) z
      | inr i => exact hAffine (positive i) (promoted i)
    · exact ((analyticAtShiftedMonomialUnit promoted positive _ hz).mul
        (analyticAt_mixedFeatureProjection ((finSuccEquiv n).symm none) z)).mul (hAffine (center none) _)
  let C : MixedFeatureChart (MixedAxes (Fin n ⊕ η) κ × ℝ) :=
    { generalizedDim := n
      ordinaryDim := k
      featureCount := n + 1
      powers := rows
      powers_nonneg := hRows
      openDomain := O
      isOpen_openDomain := Metric.isOpen_ball
      enclosure := K
      isCompact_enclosure := hK
      enclosure_nonneg := fun _ hx ↦ hx.2
      domain_subset := fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
      featureOpen := W
      isOpen_featureOpen := hGood.preimage continuous_snd
      mapsTo_featureOpen := fun x hx ↦ (hKValid x hx).2
      coordinates := coords
      analytic_coordinates := hCoords }
  have hRead (x : MixedAxes (Fin n) (Fin k)) (i : Fin n) :
      readAxis i (monomialFeatureLift rows x) = x.1 i := by
    simp only [readAxis, rows, monomialFeatureLift, Equiv.apply_symm_apply, Option.elim_some]
    exact (monomialFeatureLift_axis (fun _ ↦ 1) x i).trans (Real.rpow_one _)
  have hScale (x : MixedAxes (Fin n) (Fin k)) : liftScale (monomialFeatureLift rows x) =
      ∏ j, (shift x).1 j ^ weight j := by
    calc
      _ = shiftedMonomialUnit promoted positive (fun i ↦ weight (.inr i))
          (monomialFeatureLift rows x) * ∏ j, x.1 j ^ weight (.inl j) := by
        simp only [liftScale, monomialFeatureLift, rows, Equiv.apply_symm_apply, Option.elim_none]
      _ = _ := (recenteredMonomial_eq promoted positive weight rows x).symm
  have hEval (x) : C.eval x = ratioModification weight (shift x) := by
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) ?_
    · cases i with
      | inl i => exact hRead x i
      | inr i => rfl
    · exact congrArg (· * (shift x).2 none) (hScale x)
  have hZero : 0 ∈ C.domain := ⟨Metric.mem_ball_self (half_pos hr), (le_rfl : (0 : Fin n → ℝ) ≤ 0)⟩
  have hMaps : Set.MapsTo shift C.domain (U ∩ {y | 0 ≤ y.1}) := by
    intro x hx
    have hv := hKValid x (C.domain_subset hx)
    refine ⟨hv.1, ?_⟩
    intro i
    cases i with
    | inl i => exact hx.2 i
    | inr i => exact (hv.2 i).le
  refine ⟨C, keep, slot, hZero, hMaps, hEval, ?_⟩
  -- Retained axes give degree-one factors; promoted axes are positive units.
  intro i
  cases i with
  | inl i =>
    refine ⟨⟨false, axis i, hAxis i, fun _ ↦ 1, fun _ _ ↦ analyticAt_const,
      fun _ _ ↦ one_ne_zero, ?_⟩⟩
    intro x _
    have hCoord : (C.eval x).1.1 (.inl i) = x.1 i :=
      congrArg (fun z ↦ z.1.1 (.inl i)) (hEval x)
    have hProd : (∏ j, x.1 j ^ axis i j) = x.1 i :=
      (monomialFeatureLift_axis (fun _ ↦ 1) x i).trans (Real.rpow_one _)
    have hEq : (C.coordinates (monomialFeatureLift C.powers x)).1.1 (.inl i) =
        ∏ j, x.1 j ^ axis i j := hCoord.trans hProd.symm
    simpa only [Bool.false_eq_true, ite_false, one_mul] using hEq
  | inr i =>
    refine ⟨⟨false, 0, fun _ ↦ le_rfl, fun z ↦ positive i + z.2 (promoted i),
      fun _ _ ↦ hAffine (positive i) _, fun x hx ↦ ne_of_gt ((hKValid x hx).2 i), ?_⟩⟩
    intro x _
    simp only [Bool.false_eq_true, ite_false, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one,
      mul_one]
    rfl

/-- Substitution at a bounded ratio extracts the common
monomial power even when the balancing monomial is zero. -/
private lemma boundedRatioExpansionFactor {ι : Type*} [Fintype ι]
    {point least : ι → ℝ} (hPoint : 0 ≤ point) (hLeastNonneg : 0 ≤ least)
    {degree : ℕ} (degrees : Finset ℕ) (hDegrees : ∀ i ∈ degrees, i ≤ degree)
    (exponent : ℕ → ι → ℝ) (hLeast : ∀ i ∈ degrees, least ≤ exponent i)
    (lower : ℕ → ℝ) (leading : ℝ → ℝ) (ratio : ℝ) :
    let scale := ∏ j, point j ^ least j
    let diff (i : ℕ) := ∏ j, point j ^ (exponent i j - least j)
    (scale * ratio) ^ degree * leading (scale * ratio) +
        ∑ i ∈ degrees, (scale * ratio) ^ i * (∏ j, point j ^ exponent i j) ^
          (degree - i) * lower i =
      scale ^ degree * (ratio ^ degree * leading (scale * ratio) +
        ∑ i ∈ degrees, ratio ^ i * diff i ^ (degree - i) * lower i) := by
  intro scale diff
  -- The difference exponents account for the entire lower coefficient, with no division.
  rw [mul_add, Finset.mul_sum, mul_pow, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hFactor : (∏ j, point j ^ exponent i j) = scale * diff i := by
    dsimp only [scale, diff]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_add_of_nonneg (hPoint j) (hLeastNonneg j) (sub_nonneg.mpr (hLeast i hi j)),
      add_sub_cancel]
  rw [hFactor, mul_pow, mul_pow]
  have hPower : scale ^ i * scale ^ (degree - i) = scale ^ degree := by
    rw [← pow_add, Nat.add_sub_of_le (hDegrees i hi)]
  calc
    _ = (scale ^ i * scale ^ (degree - i)) *
        (ratio ^ i * diff i ^ (degree - i) * lower i) := by ring
    _ = _ := by rw [hPower]

/-- The base features of a ratio point omit its signed
ratio coordinate. -/
private noncomputable def ratioBaseFeatures {ι κ β : Type*} [Fintype ι]
    (powers : β → ι → ℝ) (y : MixedAxes ι (Option κ)) : MixedAxes β κ :=
  monomialFeatureLift powers (y.1, fun j ↦ y.2 (some j))

/-- The normalized bounded-ratio residual uses one row
for the scale and the differences from the least exponent for the lower terms. -/
private noncomputable def ratioResidualValue {ι κ β : Type*} [Fintype ι]
    (powers : β → ι → ℝ) (least : ι → ℝ) (exponent : ℕ → ι → ℝ)
    (degree : ℕ) (degrees : Finset ℕ) (lower : ℕ → MixedAxes β κ → ℝ)
    (leading : MixedAxes β κ × ℝ → ℝ) (y : MixedAxes ι (Option κ)) : ℝ :=
  let base := ratioBaseFeatures powers y
  y.2 none ^ degree * leading (base, (ratioModification least y).2) +
    ∑ i ∈ degrees, y.2 none ^ i * (∏ j, y.1 j ^ (exponent i j - least j)) ^ (degree - i) * lower i base

/-- The old face center is the image of physical zero,
irrespective of which independent features have exponent zero. -/
private lemma recenterRatioFace_zero {ι η κ : Type*} {n k : ℕ} (keep : ι → Fin n)
    (slot : η ⊕ Option κ → Fin k) (positive : η → ℝ) (center : Option κ → ℝ) :
    recenterRatioFace keep slot positive center 0 = (Sum.elim (0 : ι → ℝ) positive, center) := by
  -- All translated coordinates have zero increment at the physical origin.
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · cases i with
    | inl i => rfl
    | inr i => simp only [recenterRatioFace, Sum.elim_inr, Prod.snd_zero, Pi.zero_apply, add_zero]
  · simp only [recenterRatioFace, Prod.snd_zero, Pi.zero_apply, add_zero]

/-- At a zero-scale center, the ratio residual is
analytic in the retained base powers, the scale, and the difference rows. -/
private lemma existsRecenteredRatioResidual {η κ β : Type*} [Fintype η] [Fintype κ] [Fintype β]
    {n m k : ℕ} (keep : Fin n ≃ Fin m) (slot : η ⊕ Option κ ≃ Fin k)
    (positive : η → ℝ) (hPositive : ∀ i, 0 < positive i) (center : Option κ → ℝ)
    (powers : β → Fin n ⊕ η → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    (least : Fin n ⊕ η → ℝ) (hLeast : 0 ≤ least) (exponent : ℕ → Fin n ⊕ η → ℝ)
    (degree : ℕ) (degrees : Finset ℕ) (hOrdered : ∀ i ∈ degrees, least ≤ exponent i)
    (lower : ℕ → MixedAxes β κ → ℝ) (leading : MixedAxes β κ × ℝ → ℝ)
    (hLower : ∀ i ∈ degrees, AnalyticAt ℝ (lower i)
      (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center)))
    (hLeading : AnalyticAt ℝ leading (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center), 0))
    (hScale : (∏ j, Sum.elim (0 : Fin n → ℝ) positive j ^ least j) = 0) :
    ∃ (rows : (β ⊕ Option ↑degrees) → Fin m → ℝ) (residual : MixedAxes (β ⊕ Option ↑degrees) (Fin k) → ℝ),
      (∀ a j, 0 ≤ rows a j) ∧ AnalyticAt ℝ residual (monomialFeatureLift rows 0) ∧
      ∀ x, residual (monomialFeatureLift rows x) =
        ratioResidualValue powers least exponent degree degrees lower leading
          (recenterRatioFace keep slot positive center x) := by
  classical
  let A := β ⊕ Option ↑degrees
  let all : A → Fin n ⊕ η → ℝ := Sum.elim powers (fun i ↦
    i.elim least (fun i j ↦ exponent i.val j - least j))
  let rows (a : A) (j : Fin m) := all a (.inl (keep.symm j))
  have hRows (a j) : 0 ≤ rows a j := by
    cases a with
    | inl b => exact hPowers b _
    | inr a =>
      cases a with
      | none => exact hLeast _
      | some i => exact sub_nonneg.mpr (hOrdered i.val i.property _)
  obtain ⟨read, hRead, hEval⟩ := existsAnalyticFaceFeatureMap
    (fun i ↦ slot (.inl i)) (fun j ↦ slot (.inr j)) positive center all
  have hReadEval (x : MixedAxes (Fin m) (Fin k)) : read (monomialFeatureLift rows x) =
      monomialFeatureLift all (recenterRatioFace keep slot positive center x) := by
    let y : MixedAxes (Fin n) (Fin k) := (fun i ↦ x.1 (keep i), x.2)
    have hReindex : monomialFeatureLift rows x =
        monomialFeatureLift (fun a i ↦ all a (.inl i)) y := by
      refine Prod.ext (funext fun a ↦ ?_) rfl
      have hProd := keep.symm.prod_comp (fun i ↦ x.1 (keep i) ^ all a (.inl i))
      simpa only [monomialFeatureLift, rows, Equiv.apply_symm_apply, y] using hProd
    rw [hReindex]
    exact hEval y
  -- Form the residual on independent, uncentered features before taking the face pullback.
  let base (z : MixedAxes A (Option κ)) : MixedAxes β κ := (fun b ↦ z.1 (.inl b), fun j ↦ z.2 (some j))
  let signed (z : MixedAxes A (Option κ)) := z.2 none
  let modified (z : MixedAxes A (Option κ)) := (base z, z.1 (.inr none) * signed z)
  let formula (z : MixedAxes A (Option κ)) := signed z ^ degree * leading (modified z) +
    ∑ i : ↑degrees, signed z ^ i.val * z.1 (.inr (some i)) ^ (degree - i.val) * lower i.val (base z)
  let y₀ : MixedAxes (Fin n ⊕ η) (Option κ) := (Sum.elim (0 : Fin n → ℝ) positive, center)
  let z₀ := monomialFeatureLift all y₀
  have hBase : AnalyticAt ℝ base z₀ :=
    (AnalyticAt.pi fun b ↦ analyticAt_mixedFeatureProjection (.inl b) z₀).prod
      (AnalyticAt.pi fun j ↦ ((ContinuousLinearMap.proj (some j) : (Option κ → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        analyticAt_snd)
  have hSigned : AnalyticAt ℝ signed z₀ :=
    ((ContinuousLinearMap.proj none : (Option κ → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  have hModified : AnalyticAt ℝ modified z₀ :=
    hBase.prod ((analyticAt_mixedFeatureProjection (.inr none) z₀).mul hSigned)
  have hCenterScale : z₀.1 (.inr none) = 0 := hScale
  have hBase₀ : base z₀ = ratioBaseFeatures powers y₀ := rfl
  have hMod₀ : modified z₀ = (ratioBaseFeatures powers y₀, 0) :=
    Prod.ext rfl ((congrArg (· * signed z₀) hCenterScale).trans (zero_mul _))
  have hFormula : AnalyticAt ℝ formula z₀ := by
    refine ((hSigned.pow degree).mul (hLeading.comp_of_eq hModified hMod₀)).add ?_
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    exact ((hSigned.pow i.val).mul ((analyticAt_mixedFeatureProjection (.inr (some i)) z₀).pow _)).mul
      ((hLower i.val i.property).comp_of_eq hBase hBase₀)
  have hRead₀ : read (monomialFeatureLift rows 0) = z₀ :=
    (hReadEval 0).trans (congrArg (monomialFeatureLift all) (recenterRatioFace_zero keep slot positive center))
  have hPos₀ (i : η) : 0 < positive i + (monomialFeatureLift rows (0 : MixedAxes (Fin m) (Fin k))).2
      (slot (.inl i)) := by
    simpa only [monomialFeatureLift, Prod.snd_zero, Pi.zero_apply, add_zero] using hPositive i
  refine ⟨rows, formula ∘ read, hRows, hFormula.comp_of_eq (hRead _ hPos₀) hRead₀, ?_⟩
  intro x
  -- The same feature-square evaluates the base, scale and all difference rows.
  rw [Function.comp_apply, hReadEval]
  let y := recenterRatioFace keep slot positive center x
  let term (i : ℕ) := y.2 none ^ i * (∏ j, y.1 j ^ (exponent i j - least j)) ^ (degree - i) *
    lower i (ratioBaseFeatures powers y)
  have hSum : (∑ i : ↑degrees, term i.val) = ∑ i ∈ degrees, term i := by
    simpa only [Finset.attach_eq_univ] using Finset.sum_attach degrees term
  exact congrArg (fun s ↦ y.2 none ^ degree * leading
    (ratioBaseFeatures powers y, (ratioModification least y).2) + s) hSum

/-- The direction of the signed ratio fixes all base
coordinates after recentering. -/
private def ratioDirection {η κ : Type*} {k : ℕ} (slot : η ⊕ Option κ → Fin k) (j : Fin k) : ℝ :=
  if j = slot (.inr none) then 1 else 0

/-- The recentered ratio line holds the base at its
center and translates just the signed ratio by `t`. -/
private lemma recenterRatioFace_line {ι η κ : Type*} {n k : ℕ} (keep : ι → Fin n)
    (slot : η ⊕ Option κ ≃ Fin k) (positive : η → ℝ) (center : Option κ → ℝ) (t : ℝ) :
    recenterRatioFace keep slot positive center (mixedOrdinaryLine (ratioDirection slot) t) =
      (Sum.elim (0 : ι → ℝ) positive, (fun j ↦ j.elim (center none + t) (fun i ↦ center (some i)))) := by
  -- Injectivity of the slot map separates the varying ratio from each fixed coordinate.
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · cases i with
    | inl i => rfl
    | inr i =>
      have hNe : slot (.inl i) ≠ slot (.inr none) := by
        intro h
        cases slot.injective h
      simp only [recenterRatioFace, Sum.elim_inr, mixedOrdinaryLine, ratioDirection, Pi.smul_apply,
        ite_eq_right hNe, smul_zero, add_zero]
  · cases j with
    | none =>
      simp only [recenterRatioFace, mixedOrdinaryLine, ratioDirection, Pi.smul_apply,
        ite_true, smul_eq_mul, mul_one, Option.elim_none]
    | some j =>
      have hNe : slot (.inr (some j)) ≠ slot (.inr none) := by
        intro h
        cases Sum.inr.inj (slot.injective h)
      simp only [recenterRatioFace, mixedOrdinaryLine, ratioDirection, Pi.smul_apply,
        ite_eq_right hNe, smul_zero, add_zero, Option.elim_some]

/-- A zero-scale ratio residual restricted to its
physical signed line has smaller order whenever a least row survives. -/
private lemma ratioResidualPhysicalOrder {η κ β : Type*} [Fintype η]
    {n m k d i₀ : ℕ} (keep : Fin n → Fin m) (slot : η ⊕ Option κ ≃ Fin k)
    (positive : η → ℝ) (center : Option κ → ℝ) (powers : β → Fin n ⊕ η → ℝ)
    (least : Fin n ⊕ η → ℝ) (exponent : ℕ → Fin n ⊕ η → ℝ)
    (degrees : Finset ℕ) (hDeg : ∀ i ∈ degrees, i < d) (hi₀ : i₀ ∈ degrees)
    (hAttained : exponent i₀ = least) (lower : ℕ → MixedAxes β κ → ℝ)
    (leading : MixedAxes β κ × ℝ → ℝ)
    (hLower : lower i₀ (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center)) ≠ 0)
    (hLeading : leading (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center), 0) ≠ 0)
    (hScale : (∏ j, Sum.elim (0 : Fin n → ℝ) positive j ^ least j) = 0) :
    ∃ r : ℕ, r < d + 1 ∧ analyticOrderAt (fun t : ℝ ↦
      ratioResidualValue powers least exponent (d + 1) degrees lower leading
        (recenterRatioFace keep slot positive center (mixedOrdinaryLine (ratioDirection slot) t))) 0 =
      (r : ℕ∞) := by
  let point := Sum.elim (0 : Fin n → ℝ) positive
  let base := ratioBaseFeatures powers (point, center)
  -- The centered residual has lower order on the zero-scale fiber.
  obtain ⟨r, hr, hOrder⟩ := exists_analyticOrderAt_centered_ratio degrees hDeg hi₀ exponent hAttained
    (fun i ↦ lower i base) hLower (fun t ↦ leading (base, t)) hLeading hScale (center none)
  refine ⟨r, hr, (analyticOrderAt_congr (Filter.Eventually.of_forall ?_)).trans hOrder⟩
  intro t
  rw [recenterRatioFace_line]
  simp only [ratioResidualValue, ratioModification, ratioBaseFeatures, Option.elim_none,
    Option.elim_some, hScale, zero_mul, point, base, mul_assoc]

/-- The power of the balancing monomial splits into
the retained power and the positive part from promoted coordinates. -/
private lemma recenteredRatioScalePow {ι η κ α : Type*} [Fintype ι] [Fintype η] {m k : ℕ}
    (keep : ι ≃ Fin m) (slot : η ⊕ Option κ → Fin k) (positive : η → ℝ) (center : Option κ → ℝ)
    (weight : ι ⊕ η → ℝ) (powers : α → Fin m → ℝ) (d : ℕ) {x : MixedAxes (Fin m) (Fin k)}
    (hPoint : 0 ≤ (recenterRatioFace keep slot positive center x).1) :
    (∏ j, (recenterRatioFace keep slot positive center x).1 j ^ weight j) ^ d =
      shiftedMonomialUnit (fun i ↦ slot (.inl i)) positive (fun i ↦ weight (.inr i) * d)
        (monomialFeatureLift powers x) * ∏ j, x.1 j ^ (weight (.inl (keep.symm j)) * d) := by
  let y := recenterRatioFace keep slot positive center x
  -- Raise each generalized factor before splitting the finite product over the face.
  have hPow : (∏ j, y.1 j ^ weight j) ^ d = ∏ j, y.1 j ^ (weight j * d) := by
    rw [← Real.rpow_natCast, ← Real.finsetProd_rpow _ _ (fun j _ ↦ Real.rpow_nonneg (hPoint j) _)]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul (hPoint j) _ _).symm
  have hIndices := keep.symm.prod_comp (fun i ↦ x.1 (keep i) ^ (weight (.inl i) * (d : ℝ)))
  calc
    _ = ∏ j, y.1 j ^ (weight j * d) := hPow
    _ = _ := by
      rw [Fintype.prod_sum_type, mul_comm]
      refine congrArg₂ (· * ·) rfl ?_
      simpa only [y, recenterRatioFace, Sum.elim_inl, Equiv.apply_symm_apply] using hIndices.symm

/-- A prepared centered expansion admits a normalized
image cover near each zero-scale ratio center, given the smaller-order cover. -/
private lemma existsBoundedRatioPatchOfOrderInduction {η κ β : Type*}
    [Fintype η] [Fintype κ] [Fintype β] {n d i₀ : ℕ}
    (positive : η → ℝ) (hPos : ∀ i, 0 < positive i) (center : Option κ → ℝ)
    (powers : β → Fin n ⊕ η → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    (least : Fin n ⊕ η → ℝ) (hLeast : 0 ≤ least) (exponent : ℕ → Fin n ⊕ η → ℝ)
    (degrees : Finset ℕ) (hDeg : ∀ i ∈ degrees, i < d) (hi₀ : i₀ ∈ degrees)
    (hAttained : exponent i₀ = least) (hOrdered : ∀ i ∈ degrees, least ≤ exponent i)
    (lower : ℕ → MixedAxes β κ → ℝ) (leading : MixedAxes β κ × ℝ → ℝ)
    (hLower : ∀ i ∈ degrees, AnalyticAt ℝ (lower i)
      (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center)))
    (hLeading : AnalyticAt ℝ leading (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center), 0))
    (hLive : lower i₀ (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center)) ≠ 0)
    (hUnit : leading (ratioBaseFeatures powers (Sum.elim (0 : Fin n → ℝ) positive, center), 0) ≠ 0)
    (hScale : (∏ j, Sum.elim (0 : Fin n → ℝ) positive j ^ least j) = 0)
    {U : Set (MixedAxes (Fin n ⊕ η) (Option κ))}
    (hU : U ∈ 𝓝 (Sum.elim (0 : Fin n → ℝ) positive, center))
    (test : MixedAxes (Fin n ⊕ η) κ × ℝ → ℝ)
    (hExpansion : ∀ y ∈ U ∩ {y | 0 ≤ y.1},
      test (ratioModification least y) = (ratioModification least y).2 ^ (d + 1) *
        leading (ratioBaseFeatures powers y, (ratioModification least y).2) +
        ∑ i ∈ degrees, (ratioModification least y).2 ^ i *
          (∏ j, y.1 j ^ exponent i j) ^ (d + 1 - i) * lower i (ratioBaseFeatures powers y))
    (normalize : ∀ {m k : ℕ}, m + k = n + Fintype.card (η ⊕ Option κ) →
      ∀ (rows : (β ⊕ Option ↑degrees) → Fin m → ℝ), (∀ a j, 0 ≤ rows a j) →
      ∀ (g : MixedAxes (β ⊕ Option ↑degrees) (Fin k) → ℝ),
      AnalyticAt ℝ g (monomialFeatureLift rows 0) → ∀ direction r, 0 < r → r < d + 1 →
      analyticOrderAt (fun t : ℝ ↦ g (monomialFeatureLift rows (mixedOrdinaryLine direction t))) 0 =
        (r : ℕ∞) → HasPhysicalChartCover (g ∘ monomialFeatureLift rows) Set.univ) :
    ∃ W : Set (MixedAxes (Fin n ⊕ η) (Option κ)), IsOpen W ∧
      (Sum.elim (0 : Fin n → ℝ) positive, center) ∈ W ∧
      ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin n ⊕ η) κ × ℝ))
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        Nonempty (MixedFeatureFactor (chart j) test) ∧
        (∀ i : Fin n ⊕ η, Nonempty (MixedFeatureFactor (chart j) (fun z ↦ z.1.1 i))) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + Fintype.card (η ⊕ Option κ) ∧
        (chart j).eval '' (chart j).domain ⊆ ratioModification least '' (U ∩ {y | 0 ≤ y.1})) ∧
      ∀ z ∈ ratioModification least '' (W ∩ {y | 0 ≤ y.1}), ∃ j, z ∈ (chart j).eval '' core j := by
  -- Construct the parent and use the same affine recentering for evaluation and slice order.
  obtain ⟨parent, keep, slot, hZero, hMaps, hParent, hCoordinates⟩ :=
    MixedFeatureChart.existsFaceRecenteredRatioParent n positive hPos center least hLeast hU
  obtain ⟨rows, residual, hRows, hResidual, hResidualEval⟩ :=
    existsRecenteredRatioResidual keep slot positive hPos center powers hPowers least hLeast exponent
      (d + 1) degrees hOrdered lower leading hLower hLeading hScale
  obtain ⟨r, hr, hrOrder⟩ := ratioResidualPhysicalOrder keep slot positive center powers least exponent
    degrees hDeg hi₀ hAttained lower leading hLive hUnit hScale
  have hOrder : analyticOrderAt (fun t : ℝ ↦ residual
      (monomialFeatureLift rows (mixedOrdinaryLine (ratioDirection slot) t))) 0 = (r : ℕ∞) :=
    (analyticOrderAt_congr (Filter.Eventually.of_forall fun t ↦ hResidualEval _)).trans hrOrder
  let factor : MixedAxes (β ⊕ Option ↑degrees) (Fin parent.ordinaryDim) → ℝ :=
    shiftedMonomialUnit (fun i ↦ slot (.inl i)) positive
    (fun i ↦ least (.inr i) * ((d + 1 : ℕ) : ℝ))
  have hFixed (i : η) : ratioDirection slot (slot (.inl i)) = 0 := by
    have hNe : slot (.inl i) ≠ slot (.inr none) := by
      intro h
      cases slot.injective h
    exact ite_eq_right hNe
  obtain ⟨hFactor, hFactorPos, hConst⟩ := shiftedMonomialUnit_spec (fun i ↦ slot (.inl i)) positive
    (fun i ↦ least (.inr i) * ((d + 1 : ℕ) : ℝ)) hPos rows (ratioDirection slot) hFixed
  let weight (j : Fin parent.generalizedDim) := least (.inl (keep.symm j)) * ((d + 1 : ℕ) : ℝ)
  have hWeight : 0 ≤ weight := fun j ↦ mul_nonneg (hLeast _) (Nat.cast_nonneg _)
  -- Multiply the two scale factors; neither step divides by the balancing monomial.
  have hEq (x) (hx : x ∈ parent.domain) : test (parent.eval x) =
      (residual * factor) (monomialFeatureLift rows x) * ∏ i, x.1 i ^ weight i := by
    let y := recenterRatioFace keep slot positive center x
    let M := ∏ j, y.1 j ^ least j
    have hy := hMaps hx
    have hScalePow : M ^ (d + 1) = factor (monomialFeatureLift rows x) * ∏ i, x.1 i ^ weight i :=
      recenteredRatioScalePow keep slot positive center least rows (d + 1) hy.2
    have hAlgebra := boundedRatioExpansionFactor hy.2 hLeast degrees
      (fun i hi ↦ ((hDeg i hi).trans (Nat.lt_succ_self d)).le) exponent hOrdered
      (fun i ↦ lower i (ratioBaseFeatures powers y)) (fun t ↦ leading (ratioBaseFeatures powers y, t)) (y.2 none)
    calc
      test (parent.eval x) = test (ratioModification least y) := congrArg test (hParent x)
      _ = M ^ (d + 1) * ratioResidualValue powers least exponent (d + 1) degrees lower leading y :=
        (hExpansion y hy).trans hAlgebra
      _ = _ := by
        rw [← hResidualEval x, hScalePow, Pi.mul_apply]
        ac_rfl
  let inherited := Set.range (fun i : Fin n ⊕ η ↦ fun z : MixedAxes (Fin n ⊕ η) κ × ℝ ↦ z.1.1 i)
  have hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g) := by
    rintro g ⟨i, rfl⟩
    exact hCoordinates i
  have hDim : parent.generalizedDim + parent.ordinaryDim = n + Fintype.card (η ⊕ Option κ) := by
    simpa only [Fintype.card_fin] using congrArg₂ (· + ·)
      (Fintype.card_congr keep.symm) (Fintype.card_congr slot.symm)
  obtain ⟨V, hV, hV₀, count, chart, core, hCharts, hCover⟩ := parent.existsRecenteredRatioPatch rows hRows
    residual factor hResidual hFactor (ratioDirection slot) (ne_of_gt hFactorPos)
    (Filter.Eventually.of_forall hConst) hr hOrder test weight hWeight hEq hInherited
    (fun g hg j hj hjd hjOrder ↦ normalize hDim rows hRows g hg (ratioDirection slot) j hj hjd hjOrder)
    hZero
  obtain ⟨W, hW, hW₀, hPreimage⟩ := recenterRatioFace_relativeCover keep slot positive center
    (hV.inter parent.isOpen_openDomain) ⟨hV₀, hZero.1⟩
  -- Transfer coverage back to the old ratio neighborhood, not just the centered parameter ball.
  refine ⟨W, hW, hW₀, count, chart, core, ?_, ?_⟩
  · intro j
    obtain ⟨hK, hDom, ht, hKeep, hb, hImage⟩ := hCharts j
    refine ⟨hK, hDom, ht, fun i ↦ hKeep _ ⟨i, rfl⟩, hb.trans_eq hDim, hImage.trans ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hMaps hx, (hParent x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, ⟨hxV, hxPos⟩, rfl⟩ := hPreimage hy
    exact hCover _ ⟨x, ⟨hxV.1, ⟨hxV.2, hxPos⟩⟩, hParent x⟩

/-- Compactness promotes local finite covers to one finite
cover by the same admissible sets. -/
private lemma existsFiniteCoverOfLocalCovers {X A : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (image : A → Set X)
    (hLocal : ∀ y ∈ K, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      ∃ charts : Finset A, ∀ x ∈ K ∩ V, ∃ c ∈ charts, x ∈ image c) :
    ∃ charts : Finset A, ∀ x ∈ K, ∃ c ∈ charts, x ∈ image c := by
  classical
  -- Select a finite subcover of the open neighborhoods, then retain all their charts.
  have hPatch (y : K) := hLocal y y.property
  choose patch hOpen hCenter family hFamily using hPatch
  obtain ⟨used, hUsed⟩ := hK.elim_finite_subcover patch hOpen fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hCenter ⟨x, hx⟩⟩
  refine ⟨used.biUnion family, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hUsed hx)
  obtain ⟨c, hc, hxc⟩ := hFamily y x ⟨hx, hxy⟩
  exact ⟨c, Finset.mem_biUnion.mpr ⟨y, hy, hc⟩, hxc⟩

/-- Local normalizations of a new test on a compact parent
core can be composed into a finite refinement preserving all inherited factors. -/
private lemma MixedFeatureChart.existsRefinedCoreCover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain) (test : E → ℝ)
    {inherited : Set (E → ℝ)} (hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g))
    (hLocal : ∀ y ∈ K, HasPhysicalChartCoverAt (test ∘ parent.eval) y Set.univ) :
    ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart E)
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        Nonempty (MixedFeatureFactor (chart j) test) ∧
        (∀ g ∈ inherited, Nonempty (MixedFeatureFactor (chart j) g)) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ parent.generalizedDim + parent.ordinaryDim ∧
        (chart j).eval '' (chart j).domain ⊆ parent.eval '' parent.domain) ∧
      ∀ x ∈ parent.eval '' K, ∃ j, x ∈ (chart j).eval '' core j := by
  classical
  -- Index admissible children by a chart and its compact core, not by a point of the patch.
  let X := MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)
  let A := Σ c : MixedFeatureChart X,
    { L : Set (MixedAxes (Fin c.generalizedDim) (Fin c.ordinaryDim)) //
      IsCompact L ∧ L ⊆ c.domain ∧ Nonempty (MixedFeatureFactor c (test ∘ parent.eval)) ∧
      (∀ i : Fin parent.generalizedDim, Nonempty (MixedFeatureFactor c (fun z ↦ z.1 i))) ∧
      c.generalizedDim + c.ordinaryDim ≤ parent.generalizedDim + parent.ordinaryDim ∧
      (∀ x ∈ c.domain, 0 ≤ (c.eval x).1) }
  let image (a : A) : Set X := a.1.eval '' a.2.val
  have hLocalImage (y : X) (hy : y ∈ K) : ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      ∃ patches : Finset A, ∀ x ∈ K ∩ V, ∃ a ∈ patches, x ∈ image a := by
    obtain ⟨V, hV, hyV, count, child, core, hChild, hCover⟩ := hLocal y hy
    have hOrthant (j : Fin count) (x) (hx : x ∈ (child j).domain) :
        0 ≤ ((child j).eval x).1 := ((hChild j).2.2.2.2.2 ⟨x, hx, rfl⟩).2
    let patch (j : Fin count) : A :=
      ⟨child j, core j, (hChild j).1, (hChild j).2.1, (hChild j).2.2.1,
        (hChild j).2.2.2.1, (hChild j).2.2.2.2.1, hOrthant j⟩
    refine ⟨V, hV, hyV, Finset.univ.image patch, ?_⟩
    intro x hx
    obtain ⟨j, hj⟩ := hCover x hx.2 (hInside hx.1).2
    exact ⟨patch j, Finset.mem_image_of_mem patch (Finset.mem_univ j), hj⟩
  obtain ⟨patches, hPatches⟩ := existsFiniteCoverOfLocalCovers hK image hLocalImage
  have hCover (x : X) (hx : x ∈ K) : ∃ a : patches, x ∈ a.val.1.eval '' a.val.2.val := by
    obtain ⟨a, ha, hxa⟩ := hPatches x hx
    exact ⟨⟨a, ha⟩, hxa⟩
  -- Compose with exponent zero, restricting each child core over the closed parent core.
  have hScale (y : X) (_ : y ∈ parent.domain) : test (parent.eval y) =
      (test ∘ parent.eval) y * ∏ i : Fin parent.generalizedDim, y.1 i ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, Finset.prod_const_one, mul_one, Function.comp_apply]
  obtain ⟨post, core, hPost, hPostCover⟩ := parent.exists_scaled_image_core_cover test
    (test ∘ parent.eval) 0 (le_refl 0) hScale hK.isClosed hInside
    (fun a : patches ↦ a.val.1) (fun a ↦ a.val.2.val)
    (fun a ↦ ⟨a.val.2.property.1, a.val.2.property.2.1⟩) hCover
    (fun a ↦ ⟨a.val.2.property.2.2.1, a.val.2.property.2.2.2.1⟩)
    (fun a ↦ a.val.2.property.2.2.2.2.2) hInherited
  let e := Fintype.equivFin patches
  refine ⟨_, fun j ↦ post (e.symm j), fun j ↦ core (e.symm j), ?_, ?_⟩
  · intro j
    obtain ⟨hComp, hSub, _, hg, ho, hTest, hKeep, hImage⟩ := hPost (e.symm j)
    have hDim : (post (e.symm j)).generalizedDim + (post (e.symm j)).ordinaryDim ≤
        parent.generalizedDim + parent.ordinaryDim := by
      rw [hg, ho]
      exact (e.symm j).val.2.property.2.2.2.2.1
    exact ⟨hComp, hSub, hTest, hKeep, hDim, hImage⟩
  · intro x hx
    obtain ⟨a, ha⟩ := hPostCover x hx
    exact ⟨e a, (congrArg (fun j ↦ x ∈ (post j).eval '' core j) (e.symm_apply_apply a)).mpr ha⟩

/-- Local scalar normalization in dimensions at most `dim`
refines a compact chart core to normalize any finite family of analytic tests. -/
private lemma MixedFeatureChart.existsFamilyCoreCoverOfScalarCovers {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain)
    {dim : ℕ} (hDim : parent.generalizedDim + parent.ordinaryDim ≤ dim)
    (hScalar : ∀ {n k a : ℕ}, n + k ≤ dim →
      ∀ (p : Fin a → Fin n → ℝ), (∀ i j, 0 ≤ p i j) →
      ∀ (y : MixedAxes (Fin n) (Fin k)), 0 ≤ y.1 →
      ∀ (g : MixedAxes (Fin a) (Fin k) → ℝ), AnalyticAt ℝ g (monomialFeatureLift p y) →
        HasPhysicalChartCoverAt (g ∘ monomialFeatureLift p) y Set.univ)
    (tests : Finset (E → ℝ))
    (hTest : ∀ g ∈ tests, AnalyticOnNhd ℝ g (parent.eval '' parent.domain)) :
    ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart E)
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        (∀ g ∈ tests, Nonempty (MixedFeatureFactor (chart j) g)) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ dim ∧
        (chart j).eval '' (chart j).domain ⊆ parent.eval '' parent.domain) ∧
      ∀ x ∈ parent.eval '' K, ∃ j, x ∈ (chart j).eval '' core j := by
  classical
  induction tests using Finset.induction_on with
  | empty =>
    -- With no tests to add, the original core is a one-chart cover.
    refine ⟨1, fun _ ↦ parent, fun _ ↦ K, fun _ ↦ ⟨hK, hInside, ?_, hDim, le_rfl⟩,
      fun x hx ↦ ⟨0, hx⟩⟩
    intro g hg
    exact (Finset.notMem_empty g hg).elim
  | @insert g tests _ ih =>
    -- The old family stays analytic on every inherited image after refinement.
    obtain ⟨count, chart, core, hChart, hCover⟩ := ih
      (fun f hf ↦ hTest f (Finset.mem_insert_of_mem hf))
    have hRefine (j : Fin count) := (chart j).existsRefinedCoreCover (hChart j).1 (hChart j).2.1 g
      (inherited := (tests : Set (E → ℝ))) (hChart j).2.2.1
    have hLocal (j : Fin count) (y) (hy : y ∈ core j) :
        HasPhysicalChartCoverAt (g ∘ (chart j).eval) y Set.univ := by
      have hDom := (hChart j).2.1 hy
      have hEval := (hChart j).2.2.2.2 ⟨y, hDom, rfl⟩
      have hFeature := (chart j).mapsTo_featureOpen ((chart j).domain_subset hDom)
      have hAt : AnalyticAt ℝ g ((chart j).coordinates (monomialFeatureLift (chart j).powers y)) :=
        hTest g (Finset.mem_insert_self g tests) _ hEval
      have hAnalytic := hAt.comp
        ((chart j).analytic_coordinates _ hFeature)
      exact hScalar (hChart j).2.2.2.1 (chart j).powers (chart j).powers_nonneg y hDom.2
        (g ∘ (chart j).coordinates) hAnalytic
    have hChild (j : Fin count) := hRefine j (hLocal j)
    choose size children childCore hChildren hCoverage using hChild
    -- Flatten the two finite indices only after each composite family is constructed.
    let e := Fintype.equivFin (Σ j : Fin count, Fin (size j))
    let combined (a : Σ j : Fin count, Fin (size j)) := children a.1 a.2
    let compactCore (a : Σ j : Fin count, Fin (size j)) :
        Set (MixedAxes (Fin (combined a).generalizedDim) (Fin (combined a).ordinaryDim)) :=
      childCore a.1 a.2
    refine ⟨_, fun i ↦ combined (e.symm i), fun i ↦ compactCore (e.symm i), ?_, ?_⟩
    · intro i
      let j := e.symm i
      obtain ⟨hCompact, hSub, hNew, hKeep, hBound, hImage⟩ := hChildren j.1 j.2
      refine ⟨hCompact, hSub, ?_, hBound.trans (hChart j.1).2.2.2.1,
        hImage.trans (hChart j.1).2.2.2.2⟩
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hNew
      · exact hKeep f hf
    · intro x hx
      obtain ⟨j, hj⟩ := hCover x hx
      obtain ⟨i, hi⟩ := hCoverage j x hj
      let p : Σ j : Fin count, Fin (size j) := ⟨j, i⟩
      have hp : x ∈ (combined p).eval '' compactCore p := hi
      exact ⟨e p, (congrArg (fun j ↦ x ∈ (combined j).eval '' compactCore j)
        (e.symm_apply_apply p)).mpr hp⟩

/-- In the strict-ratio branch the lower Taylor terms
cannot cancel the leading unit when the ratio bound dominates their total size. -/
private lemma strictRatioUnit_ne_zero (degrees : Finset ℕ) {d : ℕ} (hDegrees : ∀ i ∈ degrees, i < d)
    {ratio bound leading : ℝ} (hRatio : |ratio| ≤ bound) (hBound : bound ≤ 1)
    (residual lower : ℕ → ℝ) (hResidual : ∀ i ∈ degrees, residual i ∈ Set.Icc 0 1)
    (hMargin : bound * ∑ i ∈ degrees, |lower i| < |leading|) :
    leading + ∑ i ∈ degrees, (ratio * residual i) ^ (d - i) * lower i ≠ 0 := by
  let tail := ∑ i ∈ degrees, (ratio * residual i) ^ (d - i) * lower i
  have hTail : |tail| ≤ bound * ∑ i ∈ degrees, |lower i| :=
    Real.abs_ratio_tail_le degrees hDegrees hRatio hBound residual lower hResidual
  intro hZero
  have hCancel : tail = -leading := eq_neg_of_add_eq_zero_right hZero
  rw [hCancel, abs_neg] at hTail
  exact (not_lt_of_ge hTail) hMargin

/-- Split off one signed ordinary coordinate from a mixed space. -/
private def splitVerticalAxes {n k n' k' : ℕ}
    (keep : Fin n → Fin n') (slot : Fin (k + 1) → Fin k')
    (y : MixedAxes (Fin n') (Fin k')) : MixedAxes (Fin n) (Fin k) × ℝ :=
  ((y.1 ∘ keep, fun j ↦ y.2 (slot j.succ)), y.2 (slot 0))

/-- Insert a signed ordinary coordinate into the chosen
vertical slot, leaving the generalized coordinates unchanged up to reindexing. -/
private def joinVerticalAxes {n k n' k' : ℕ}
    (keep : Fin n ≃ Fin n') (slot : Fin (k + 1) ≃ Fin k')
    (z : MixedAxes (Fin n) (Fin k) × ℝ) : MixedAxes (Fin n') (Fin k') :=
  (z.1.1 ∘ keep.symm, Fin.cons z.2 z.1.2 ∘ slot.symm)

/-- Splitting the newly inserted vertical coordinate
recovers the base and the signed coordinate. -/
private lemma splitVerticalAxes_join {n k n' k' : ℕ}
    (keep : Fin n ≃ Fin n') (slot : Fin (k + 1) ≃ Fin k')
    (z : MixedAxes (Fin n) (Fin k) × ℝ) :
    splitVerticalAxes keep slot (joinVerticalAxes keep slot z) = z := by
  -- Invert the permutations, then read the head and tail of the ordinary tuple.
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) ?_
  · simp only [splitVerticalAxes, joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply]
  · simp only [splitVerticalAxes, joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply,
      Fin.cons_succ]
  · simp only [splitVerticalAxes, joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply,
      Fin.cons_zero]

/-- Joining the split axes recovers the full physical parameter. -/
private lemma joinVerticalAxes_split {n k n' k' : ℕ}
    (keep : Fin n ≃ Fin n') (slot : Fin (k + 1) ≃ Fin k')
    (y : MixedAxes (Fin n') (Fin k')) :
    joinVerticalAxes keep slot (splitVerticalAxes keep slot y) = y := by
  -- Test ordinary coordinates after enumerating them by the vertical slot and the base slots.
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [splitVerticalAxes, joinVerticalAxes, Function.comp_apply, Equiv.apply_symm_apply]
  · obtain ⟨l, rfl⟩ := slot.surjective j
    refine Fin.cases ?_ (fun i ↦ ?_) l
    · simp only [splitVerticalAxes, joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply,
        Fin.cons_zero]
    · simp only [splitVerticalAxes, joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply,
        Fin.cons_succ]

/-- Inserting the vertical slot is analytic in the base
and in the signed coordinate. -/
private lemma analyticAtJoinVerticalAxes {n k n' k' : ℕ}
    (keep : Fin n ≃ Fin n') (slot : Fin (k + 1) ≃ Fin k')
    (z : MixedAxes (Fin n) (Fin k) × ℝ) :
    AnalyticAt ℝ (joinVerticalAxes keep slot) z := by
  -- Every component is an ordinary linear projection.
  refine (AnalyticAt.pi fun i ↦ (analyticAt_mixedFeatureProjection (keep.symm i) z.1).comp
    analyticAt_fst).prod (AnalyticAt.pi fun j ↦ ?_)
  obtain ⟨l, rfl⟩ := slot.surjective j
  refine Fin.cases ?_ (fun i ↦ ?_) l
  · simpa only [joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply, Fin.cons_zero]
      using (analyticAt_snd : AnalyticAt ℝ Prod.snd z)
  · have hProj : AnalyticAt ℝ (fun w : MixedAxes (Fin n) (Fin k) × ℝ ↦ w.1.2 i) z :=
      ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        (analyticAt_snd.comp analyticAt_fst)
    simpa only [joinVerticalAxes, Function.comp_apply, Equiv.symm_apply_apply, Fin.cons_succ]
      using hProj

/-- Reading a vertical slot and the remaining
coordinates is continuous in the original mixed parameters. -/
private lemma continuousSplitVerticalAxes {n k n' k' : ℕ}
    (keep : Fin n → Fin n') (slot : Fin (k + 1) → Fin k') :
    Continuous (splitVerticalAxes keep slot) := by
  -- The split consists solely of coordinate projections on finite products.
  exact ((continuous_pi fun i ↦ (continuous_apply (keep i)).comp continuous_fst).prodMk
    (continuous_pi fun j ↦ (continuous_apply (slot j.succ)).comp continuous_snd)).prodMk
    ((continuous_apply (slot 0)).comp continuous_snd)

/-- Analytic postcomposition preserves chart parameters,
compact cores, and factors of tests agreeing on the original chart image. -/
private lemma MixedFeatureChart.existsAnalyticImageCore {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (chart : MixedFeatureChart E) {K : Set (MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ chart.domain) (f : E → F)
    (hAnalytic : ∀ z, AnalyticAt ℝ f z) :
    ∃ (image : MixedFeatureChart F)
      (core : Set (MixedAxes (Fin image.generalizedDim) (Fin image.ordinaryDim))),
      IsCompact core ∧ core ⊆ image.domain ∧
      image.generalizedDim = chart.generalizedDim ∧ image.ordinaryDim = chart.ordinaryDim ∧
      image.eval '' core = f '' (chart.eval '' K) ∧
      image.eval '' image.domain = f '' (chart.eval '' chart.domain) ∧
      ∀ (g : E → ℝ) (test : F → ℝ), (∀ y ∈ chart.eval '' chart.domain, test (f y) = g y) →
        Nonempty (MixedFeatureFactor chart g) → Nonempty (MixedFeatureFactor image test) := by
  -- Change only the analytic coordinate map, not the physical or feature domain.
  let image : MixedFeatureChart F :=
    { generalizedDim := chart.generalizedDim
      ordinaryDim := chart.ordinaryDim
      featureCount := chart.featureCount
      powers := chart.powers
      powers_nonneg := chart.powers_nonneg
      openDomain := chart.openDomain
      isOpen_openDomain := chart.isOpen_openDomain
      enclosure := chart.enclosure
      isCompact_enclosure := chart.isCompact_enclosure
      enclosure_nonneg := chart.enclosure_nonneg
      domain_subset := chart.domain_subset
      featureOpen := chart.featureOpen
      isOpen_featureOpen := chart.isOpen_featureOpen
      mapsTo_featureOpen := chart.mapsTo_featureOpen
      coordinates := f ∘ chart.coordinates
      analytic_coordinates := fun z hz ↦ (hAnalytic _).comp (chart.analytic_coordinates z hz) }
  have hEval : image.eval = f ∘ chart.eval := rfl
  refine ⟨image, K, hK, hInside, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hEval, Set.image_comp]
  · rw [hEval]
    exact Set.image_comp f chart.eval chart.domain
  · rintro g test hAgree ⟨factor⟩
    -- The pulled-back scalar agrees on the entire original chart domain.
    refine ⟨{
      isZero := factor.isZero
      exponent := factor.exponent
      exponent_nonneg := factor.exponent_nonneg
      unit := factor.unit
      analytic_unit := factor.analytic_unit
      unit_ne := factor.unit_ne
      factor_eq := fun y hy ↦ (hAgree _ ⟨y, hy, rfl⟩).trans (factor.factor_eq y hy) }⟩

/-- An analytic vertical shift over a rescaled comparison
core extends the base chart and preserves the factors of tests read from the base. -/
private lemma MixedFeatureChart.existsShiftedVerticalParent {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (base : MixedFeatureChart E)
    (sub : Fin base.generalizedDim → Fin base.generalizedDim → ℝ) (hSub : ∀ i j, 0 ≤ sub i j)
    {scale : ℝ} (hScale : 0 < scale)
    (shift : MixedAxes (Fin base.featureCount) (Fin base.ordinaryDim) → ℝ)
    (hShift : AnalyticOnNhd ℝ shift base.featureOpen)
    (decode : E × ℝ → F) (hDecode : ∀ z, AnalyticAt ℝ decode z)
    {K : Set (MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim))} (hK : IsCompact K)
    (hKPos : ∀ x ∈ K, 0 ≤ x.1)
    (hBase : ∀ x ∈ K, (fun i ↦ scale * (monomialFeatureLift sub x).1 i, x.2) ∈ base.domain)
    {τ : ℝ} {U : Set (MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim) × ℝ)}
    (hU : IsOpen U) (hKU : K ×ˢ Set.Icc (-τ) τ ⊆ U) :
    ∃ (C : MixedFeatureChart F) (keep : Fin base.generalizedDim ≃ Fin C.generalizedDim)
      (slot : Fin (base.ordinaryDim + 1) ≃ Fin C.ordinaryDim),
      let split := splitVerticalAxes keep slot
      let compare := fun x : MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim) ↦
        (fun i ↦ scale * (monomialFeatureLift sub x).1 i, x.2)
      K ×ˢ Set.Icc (-τ) τ ⊆ split '' C.domain ∧
      Set.MapsTo split C.domain (U ∩ {z | 0 ≤ z.1.1}) ∧
      (∀ y ∈ C.domain, C.eval y = decode
        (base.eval (compare (split y).1),
          shift (monomialFeatureLift base.powers (compare (split y).1)) + (split y).2)) ∧
      ∀ (g : E → ℝ) (test : F → ℝ), (∀ z, test (decode z) = g z.1) →
        Nonempty (MixedFeatureFactor base g) → Nonempty (MixedFeatureFactor C test) := by
  -- Pull back the independent base features and add a signed ordinary coordinate.
  obtain ⟨rows, read, hRows, hRead, hTransport⟩ :=
    exists_rescaled_mixed_feature_map base.powers base.powers_nonneg sub hSub hScale.le
      (k := base.ordinaryDim)
  let split := splitVerticalAxes (Equiv.refl (Fin base.generalizedDim))
    (Equiv.refl (Fin (base.ordinaryDim + 1)))
  let pack := joinVerticalAxes (Equiv.refl (Fin base.generalizedDim))
    (Equiv.refl (Fin (base.ordinaryDim + 1)))
  let compare (x : MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim)) :=
    (fun i ↦ scale * (monomialFeatureLift sub x).1 i, x.2)
  let splitF := splitVerticalAxes (Equiv.refl (Fin base.featureCount))
    (Equiv.refl (Fin (base.ordinaryDim + 1)))
  let baseFeatures := read ∘ Prod.fst ∘ splitF
  let W := baseFeatures ⁻¹' base.featureOpen
  have hReadAt (z) : AnalyticAt ℝ baseFeatures z := by
    refine (hRead _).comp (analyticAt_fst.prod (AnalyticAt.pi fun j ↦ ?_))
    exact ((ContinuousLinearMap.proj j.succ : (_ → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  have hW : IsOpen W := base.isOpen_featureOpen.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (hReadAt z).continuousAt)
  have hCompare : Continuous compare :=
    (continuous_pi fun i ↦ continuous_const.mul
      ((continuous_apply i).comp (continuous_fst.comp (continuous_monomialFeatureLift hSub)))).prodMk
      continuous_snd
  have hSplit : Continuous split := continuousSplitVerticalAxes _ _
  have hPack : Continuous pack := continuous_iff_continuousAt.mpr fun z ↦
    (analyticAtJoinVerticalAxes (Equiv.refl _) (Equiv.refl _) z).continuousAt
  have hSplitPack (z) : split (pack z) = z := splitVerticalAxes_join _ _ z
  have hFeatures (y) (hy : 0 ≤ y.1) :
      baseFeatures (monomialFeatureLift rows y) = monomialFeatureLift base.powers (compare (split y).1) :=
    hTransport (split y).1 hy
  let O := split ⁻¹' (U ∩ (compare ∘ Prod.fst) ⁻¹' base.openDomain) ∩ monomialFeatureLift rows ⁻¹' W
  have hO : IsOpen O := ((hU.inter (base.isOpen_openDomain.preimage
    (hCompare.comp continuous_fst))).preimage hSplit).inter
    (hW.preimage (continuous_monomialFeatureLift hRows))
  have hCore : IsCompact (pack '' (K ×ˢ Set.Icc (-τ) τ)) :=
    (hK.prod isCompact_Icc).image hPack
  have hCoreOpen : pack '' (K ×ˢ Set.Icc (-τ) τ) ⊆ O := by
    rintro y ⟨z, hz, rfl⟩
    have hMem := hBase z.1 hz.1
    have hFeature : baseFeatures (monomialFeatureLift rows (pack z)) ∈ base.featureOpen := by
      rw [hFeatures (pack z) (hKPos z.1 hz.1), hSplitPack]
      exact base.mapsTo_featureOpen (base.domain_subset hMem)
    refine ⟨?_, hFeature⟩
    exact (hSplitPack z).symm ▸ ⟨hKU hz, hMem.1⟩
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hCore hO hCoreOpen
  let orthant : Set (MixedAxes (Fin base.generalizedDim) (Fin (base.ordinaryDim + 1))) :=
    {y | 0 ≤ y.1}
  let coordinates := fun z ↦ decode (base.coordinates (baseFeatures z),
    shift (baseFeatures z) + (splitF z).2)
  have hCoord : AnalyticOnNhd ℝ coordinates W := by
    intro z hz
    have hVertical : AnalyticAt ℝ (fun w ↦ (splitF w).2) z :=
      ((ContinuousLinearMap.proj (0 : Fin (base.ordinaryDim + 1)) : (_ → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        analyticAt_snd
    exact (hDecode _).comp (((base.analytic_coordinates _ hz).comp (hReadAt z)).prod
      (((hShift _ hz).comp (hReadAt z)).add hVertical))
  let C : MixedFeatureChart F :=
    { generalizedDim := base.generalizedDim
      ordinaryDim := base.ordinaryDim + 1
      featureCount := base.featureCount
      powers := rows
      powers_nonneg := hRows
      openDomain := interior L
      isOpen_openDomain := isOpen_interior
      enclosure := L ∩ orthant
      isCompact_enclosure := hL.inter_right (isClosed_Ici.preimage continuous_fst)
      enclosure_nonneg := fun _ hy ↦ hy.2
      domain_subset := fun _ hy ↦ ⟨interior_subset hy.1, hy.2⟩
      featureOpen := W
      isOpen_featureOpen := hW
      mapsTo_featureOpen := fun _ hy ↦ (hLO hy.1).2
      coordinates := coordinates
      analytic_coordinates := hCoord }
  have hEval (y) (hy : 0 ≤ y.1) : C.eval y = decode
      (base.eval (compare (split y).1),
        shift (monomialFeatureLift base.powers (compare (split y).1)) + (split y).2) := by
    dsimp only [MixedFeatureChart.eval, Function.comp_apply, C, coordinates] at ⊢
    rw [hFeatures y hy]
    rfl
  have hBaseAt (y) (hy : y ∈ C.enclosure) : compare (split y).1 ∈ base.domain :=
    ⟨(hLO hy.1).1.2, fun i ↦ mul_nonneg hScale.le
      (Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ Real.rpow_nonneg (hy.2 j) (sub i j))⟩
  refine ⟨C, Equiv.refl _, Equiv.refl _, ?_, ?_, fun y hy ↦ hEval y hy.2, ?_⟩
  · intro z hz
    exact ⟨pack z, ⟨hKL ⟨z, hz, rfl⟩, hKPos z.1 hz.1⟩, hSplitPack z⟩
  · exact fun y hy ↦ ⟨(hLO (interior_subset hy.1)).1.1, hy.2⟩
  · -- Transport the entire inherited factor, including the identically zero case.
    rintro g test hTest ⟨factor⟩
    let exponent (j : Fin base.generalizedDim) := ∑ i, factor.exponent i * sub i j
    let coeff := ∏ i, scale ^ factor.exponent i
    have hCoeff : 0 < coeff := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos hScale _
    refine ⟨{
      isZero := factor.isZero
      exponent := exponent
      exponent_nonneg := fun j ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (factor.exponent_nonneg i) (hSub i j)
      unit := fun z ↦ factor.unit (baseFeatures z) * coeff
      analytic_unit := fun z hz ↦ ((factor.analytic_unit _ hz).comp (hReadAt z)).mul analyticAt_const
      unit_ne := ?_
      factor_eq := ?_ }⟩
    · intro y hy
      have hNe := factor.unit_ne _ (base.domain_subset (hBaseAt y hy))
      have hPull := hFeatures y hy.2
      exact mul_ne_zero ((congrArg factor.unit hPull).trans_ne hNe) hCoeff.ne'
    · intro y hy
      have hAt := factor.factor_eq _ (hBaseAt y (C.domain_subset hy))
      have hLeft : test (C.eval y) = g (base.eval (compare (split y).1)) :=
        (congrArg test (hEval y hy.2)).trans (hTest _)
      have hPower := rescaled_monomial_row factor.exponent factor.exponent_nonneg sub hSub hy.2 hScale.le
      calc
        test (C.eval y) = _ := hLeft.trans hAt
        _ = _ := by
          have hMonomial : (∏ i, (compare (split y).1).1 i ^ factor.exponent i) =
              coeff * ∏ j, y.1 j ^ exponent j := hPower
          rw [hMonomial, ← hFeatures y hy.2, ← mul_assoc]

/-- The live factors of a finite analytic coefficient family
on a compact chart core admit weighted comparison lifts with analytic, nonvanishing units. -/
private lemma MixedFeatureChart.existsPreparedWeightedCoefficientCores {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    {A : Type} [Finite A] [Nonempty A] (test : A → E → ℝ)
    (factor : ∀ i, MixedFeatureFactor parent (test i)) (hLive : ∀ i, (factor i).isZero = false)
    (weight : A → ℕ) (hWeight : ∀ i, 0 < weight i)
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain) :
    ∃ (B : Type) (_ : Finite B)
      (eval : B → MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) →
        MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))
      (core : B → Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)))
      (least : B → Fin parent.generalizedDim → ℝ)
      (residual : B → A → Fin parent.generalizedDim → ℝ) (index : B → A)
      (rows : B → Fin parent.featureCount → Fin parent.generalizedDim → ℝ)
      (read : B → MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) →
        MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim))
      (unit : B → A → MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) → ℝ),
      (∀ b i j, 0 ≤ rows b i j) ∧ (∀ b z, AnalyticAt ℝ (read b) z) ∧
      (∀ b, 0 ≤ least b) ∧ (∀ b i, 0 ≤ residual b i) ∧
      (∀ b, residual b (index b) = 0) ∧ (∀ b, IsCompact (core b)) ∧
      (∀ b y, y ∈ core b → y.1 ∈ Set.Icc 0 1 ∧ eval b y ∈ K) ∧
      (∀ b i, AnalyticOnNhd ℝ (unit b i) (read b ⁻¹' parent.featureOpen)) ∧
      (∀ b i y, y ∈ core b → unit b i (monomialFeatureLift (rows b) y) ≠ 0) ∧
      (∀ b y, 0 ≤ y.1 → read b (monomialFeatureLift (rows b) y) =
        monomialFeatureLift parent.powers (eval b y)) ∧
      (∀ b i y, 0 ≤ y.1 → eval b y ∈ parent.domain →
        test i (parent.eval (eval b y)) = unit b i (monomialFeatureLift (rows b) y) *
          ((∏ j, y.1 j ^ least b j) * ∏ j, y.1 j ^ residual b i j) ^ weight i) ∧
      K = (⋃ b, eval b '' core b) ∧
      ∃ (scale : ℝ) (substitution : B → Fin parent.generalizedDim → Fin parent.generalizedDim → ℝ),
        0 < scale ∧ (∀ b i j, 0 ≤ substitution b i j) ∧
        ∀ b y, eval b y = (fun i ↦ scale * (monomialFeatureLift (substitution b) y).1 i, y.2) := by
  classical
  -- Compare the roots of the exponent rows of the live factors, not the units.
  let exponent (i : A) := (factor i).exponent
  obtain ⟨B, hB, powers, least, residual, index, scale, core, hScale, hPowers, hLeast, hResidual,
      hIndex, hCore, hCube, hMonomial, hCover⟩ :=
    exists_rescaled_weighted_monomial_core_cover exponent (fun i ↦ (factor i).exponent_nonneg)
      weight hWeight hK (fun y hy ↦ (hInside hy).2)
  let eval (b : B) (y : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)) :=
    (fun j ↦ scale * (monomialFeatureLift (powers b) y).1 j, y.2)
  have hRead (b : B) := exists_rescaled_mixed_feature_map parent.powers parent.powers_nonneg
    (powers b) (hPowers b) hScale.le (k := parent.ordinaryDim)
  choose rows read hRows hAnalytic hTransport using hRead
  let coeff (i : A) := ∏ j, scale ^ exponent i j
  let unit (b : B) (i : A) (z : MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim)) :=
    (factor i).unit (read b z) * coeff i
  have hImage (b y) (hy : y ∈ core b) : eval b y ∈ K := by
    rw [hCover]
    exact Set.mem_iUnion.mpr ⟨b, y, hy, rfl⟩
  refine ⟨B, hB, eval, core, least, residual, index, rows, read, unit, hRows, hAnalytic, hLeast,
    hResidual, hIndex, hCore, fun b y hy ↦ ⟨hCube b y hy, hImage b y hy⟩, ?_, ?_, hTransport,
    ?_, hCover, scale, powers, hScale, hPowers, fun _ _ ↦ rfl⟩
  · intro b i z hz
    exact (((factor i).analytic_unit _ hz).comp (hAnalytic b z)).mul analyticAt_const
  · intro b i y hy
    have hY : 0 ≤ y.1 := (hCube b y hy).1
    have hPull := hTransport b y hY
    have hNe := (factor i).unit_ne _ (parent.domain_subset (hInside (hImage b y hy)))
    have hCoeff : 0 < coeff i := Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos hScale _
    dsimp only [unit]
    rw [hPull]
    exact mul_ne_zero hNe hCoeff.ne'
  · intro b i y hy hDom
    -- Absorb the positive rescaling constant into the pulled-back analytic unit.
    have hFact := (factor i).factor_eq _ hDom
    simp only [hLive i, Bool.false_eq_true, ite_false] at hFact
    calc
      test i (parent.eval (eval b y)) =
          (factor i).unit (monomialFeatureLift parent.powers (eval b y)) *
            (∏ j, (eval b y).1 j ^ exponent i j) := hFact
      _ = _ := by
        dsimp only [unit, coeff]
        rw [hMonomial b y hy i, ← mul_assoc, hTransport b y hy]

/-- If an attained lower coefficient vanishes and its
prepared unit is nonzero, the balancing monomial vanishes at that parameter. -/
private lemma leastMonomialZeroOfAttainedCoefficient {ι : Type*} [Fintype ι]
    (least residual : ι → ℝ) (x : ι → ℝ) {degree : ℕ} (hDegree : 0 < degree)
    (hAttained : residual = 0) {unit : ℝ} (hUnit : unit ≠ 0)
    (hCoeff : unit * ((∏ j, x j ^ least j) * ∏ j, x j ^ residual j) ^ degree = 0) :
    (∏ j, x j ^ least j) = 0 := by
  -- The attained residual contributes exactly one, so no division by the scale is needed.
  rw [hAttained] at hCoeff
  simp only [Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, mul_one] at hCoeff
  exact (pow_eq_zero_iff hDegree.ne').mp ((mul_eq_zero.mp hCoeff).resolve_left hUnit)

/-- On the signed strict-ratio chart the prepared expansion
factors by the vertical monomial to the full degree, even at a zero parameter. -/
private lemma strictRatioExpansionFactor (degrees : Finset ℕ) {degree : ℕ}
    (hDegree : ∀ i ∈ degrees, i < degree) (m : ℕ → ℝ) {s σ ratio leading : ℝ}
    (residual lower : ℕ → ℝ) (hMonomial : ∀ i ∈ degrees, m i = s * (ratio * residual i)) :
    (σ * s) ^ degree * leading +
        ∑ i ∈ degrees, (σ * s) ^ i * m i ^ (degree - i) * lower i =
      s ^ degree * (σ ^ degree * leading +
        ∑ i ∈ degrees, (ratio * residual i) ^ (degree - i) * (σ ^ i * lower i)) := by
  -- Distribute the common power and use `i + (degree - i) = degree` termwise.
  rw [mul_add, Finset.mul_sum, mul_pow]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi ↦ ?_)
  · ring
  · have hAdd : i + (degree - i) = degree := Nat.add_sub_of_le (hDegree i hi).le
    have hPow : s ^ degree = s ^ i * s ^ (degree - i) :=
      (congrArg (s ^ ·) hAdd.symm).trans (pow_add s i (degree - i))
    rw [hMonomial i hi, mul_pow, mul_pow, hPow]
    ring

/-- A continuous nonvanishing leading unit on a compact core
admits a uniform positive strict-ratio cutoff against finitely many lower terms. -/
private lemma existsUniformStrictRatioMargin {X I : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (indices : Finset I) (leading : X → ℝ) (lower : I → X → ℝ)
    (hLeading : ContinuousOn leading K) (hNonzero : ∀ x ∈ K, leading x ≠ 0)
    (hLower : ∀ i ∈ indices, ContinuousOn (lower i) K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ K, δ * ∑ i ∈ indices, |lower i x| < |leading x| := by
  by_cases hEmpty : K = ∅
  · subst K
    exact ⟨1 / 2, half_pos one_pos, half_lt_self one_pos, fun _ hx ↦ hx.elim⟩
  -- Compare the minimum leading magnitude with the maximum total lower magnitude.
  have hInhabited : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
  let mass (x : X) := ∑ i ∈ indices, |lower i x|
  have hMass : ContinuousOn mass K :=
    continuousOn_finsetSum _ fun i hi ↦ (hLower i hi).abs
  obtain ⟨low, hLow, hMin⟩ := hK.exists_isMinOn hInhabited hLeading.abs
  obtain ⟨high, hHigh, hMax⟩ := hK.exists_isMaxOn hInhabited hMass
  have hPositive : 0 < |leading low| := abs_pos.mpr (hNonzero low hLow)
  have hMassPos : 0 < mass high + 1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg (lower i high)) one_pos
  let cap := min 1 (|leading low| / (mass high + 1))
  have hCap : 0 < cap := lt_min one_pos (div_pos hPositive hMassPos)
  let δ := cap / 2
  have hδ : 0 < δ := half_pos hCap
  have hSmall : δ < cap := half_lt_self hCap
  refine ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), fun x hx ↦ ?_⟩
  have hMargin : δ * (mass high + 1) < |leading low| :=
    (lt_div_iff₀ hMassPos).mp (hSmall.trans_le (min_le_right _ _))
  calc
    δ * mass x ≤ δ * mass high := mul_le_mul_of_nonneg_left (hMax hx) hδ.le
    _ ≤ δ * (mass high + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ < |leading low| := hMargin
    _ ≤ |leading x| := hMin hx

/-- The unit of a signed strict-ratio expansion is
nonzero under the same margin as the unsigned expansion. -/
private lemma signedStrictRatioUnit_ne_zero (degrees : Finset ℕ) {degree : ℕ}
    (hDegree : ∀ i ∈ degrees, i < degree) {σ ratio bound leading : ℝ}
    (hSign : |σ| = 1) (hRatio : |ratio| ≤ bound) (hBound : bound ≤ 1)
    (residual lower : ℕ → ℝ) (hResidual : ∀ i ∈ degrees, residual i ∈ Set.Icc 0 1)
    (hMargin : bound * ∑ i ∈ degrees, |lower i| < |leading|) :
    σ ^ degree * leading +
      ∑ i ∈ degrees, (ratio * residual i) ^ (degree - i) * (σ ^ i * lower i) ≠ 0 := by
  -- Multiplying a coefficient by a sign power preserves its absolute value.
  refine strictRatioUnit_ne_zero degrees hDegree hRatio hBound residual
    (fun i ↦ σ ^ i * lower i) hResidual ?_
  simpa only [abs_mul, abs_pow, hSign, one_pow, one_mul] using hMargin

/-- Outside the strict-ratio region the signed vertical
variable is a bounded multiple of the balancing monomial. -/
private lemma existsBoundedRatioOfNotStrict {scale t δ : ℝ} (hδ : 0 < δ)
    (hNot : ¬ (0 < |t| ∧ scale ≤ δ * |t|)) :
    ∃ r : ℝ, |r| ≤ 1 / δ ∧ t = scale * r := by
  -- At `t = 0` the zero ratio works without dividing by the scale.
  by_cases ht : t = 0
  · exact ⟨0, abs_zero.trans_le (div_nonneg zero_le_one hδ.le), ht.trans (mul_zero _).symm⟩
  have hLt : δ * |t| < scale := lt_of_not_ge (fun h ↦ hNot ⟨abs_pos.mpr ht, h⟩)
  have hPos : 0 < scale := (mul_nonneg hδ.le (abs_nonneg t)).trans_lt hLt
  refine ⟨t / scale, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hPos]
    exact (div_le_div_iff₀ hPos hδ).mpr ((mul_comm _ _).trans_le (hLt.le.trans_eq (one_mul _).symm))
  · rw [← mul_div_assoc, mul_div_cancel_left₀ t hPos.ne']

/-- Finite chart families on bounded-ratio patches of a
compact fiber cover the admissible vertical images over a base neighborhood. -/
private lemma existsBoundedRatioChartCoverNearBaseFiber {X Y C : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {base : X → Y} (hBase : ContinuousOn base K)
    {scale : X → ℝ} (hScale : ContinuousOn scale K) (center : Y) (R τ : ℝ)
    (image : C → Set (X × ℝ))
    (hLocal : ∀ z : X × ℝ, z.1 ∈ K → |z.2| ≤ R → |scale z.1 * z.2| ≤ τ →
      base z.1 = center → ∃ (V : Set (X × ℝ)) (charts : Finset C), IsOpen V ∧ z ∈ V ∧
        ∀ w ∈ V, w.1 ∈ K → |w.2| ≤ R → |scale w.1 * w.2| ≤ τ →
          ∃ c ∈ charts, (w.1, scale w.1 * w.2) ∈ image c) :
    ∃ (U : Set Y) (charts : Finset C), IsOpen U ∧ center ∈ U ∧
      ∀ x ∈ K, base x ∈ U → ∀ r : ℝ, |r| ≤ R → |scale x * r| ≤ τ →
        ∃ c ∈ charts, (x, scale x * r) ∈ image c := by
  classical
  -- The admissible parameters form a closed restriction of the compact ratio cylinder.
  let cylinder := K ×ˢ Set.Icc (-R) R
  let admissible := cylinder ∩ (fun z : X × ℝ ↦ |scale z.1 * z.2|) ⁻¹' Set.Iic τ
  have hCylinder : IsCompact cylinder := hK.prod isCompact_Icc
  have hFst : Set.MapsTo (Prod.fst : X × ℝ → X) cylinder K := fun _ hz ↦ hz.1
  have hHeight : ContinuousOn (fun z : X × ℝ ↦ |scale z.1 * z.2|) cylinder :=
    ((hScale.comp continuous_fst.continuousOn hFst).mul continuous_snd.continuousOn).abs
  have hAdmissible : IsCompact admissible := hCylinder.of_isClosed_subset
    (hHeight.preimage_isClosed_of_isClosed hCylinder.isClosed isClosed_Iic) Set.inter_subset_left
  have hProject : ContinuousOn (base ∘ Prod.fst) admissible :=
    (hBase.comp continuous_fst.continuousOn hFst).mono Set.inter_subset_left
  -- Select patches over the original base point, then keep all their chart indices.
  let fiber := admissible ∩ (base ∘ Prod.fst) ⁻¹' {center}
  have hPatch (z : fiber) := hLocal z.val z.property.1.1.1
    (abs_le.mpr z.property.1.1.2) z.property.1.2 (Set.mem_singleton_iff.mp z.property.2)
  choose V family hOpen hCenter hFamily using hPatch
  obtain ⟨selected, U, hU, hUCenter, hCover⟩ :=
    IsCompact.exists_finset_cover_near_fiber hAdmissible hProject hOpen
      (fun z hz hEq ↦ ⟨⟨z, hz, hEq⟩, hCenter ⟨z, hz, hEq⟩⟩)
  refine ⟨U, selected.biUnion family, hU, hUCenter, fun x hx hxU r hr ht ↦ ?_⟩
  obtain ⟨z, hz, hzr⟩ := hCover (x, r) ⟨⟨hx, abs_le.mp hr⟩, ht⟩ hxU
  obtain ⟨c, hc, hImage⟩ := hFamily z (x, r) hzr hx hr ht
  exact ⟨c, Finset.mem_biUnion.mpr ⟨z, hz, hc⟩, hImage⟩

/-- Strict and bounded-ratio patches together cover the
whole compact vertical cylinder over a neighborhood of the original base point. -/
private lemma existsRatioChartCoverNearBaseFiber {X Y C : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {base : X → Y} (hBase : ContinuousOn base K)
    {scale : X → ℝ} (hScale : ContinuousOn scale K) (center : Y) {δ : ℝ} (hδ : 0 < δ)
    (τ : ℝ) (image : C → Set (X × ℝ)) (strict : Finset C)
    (hStrict : ∀ x ∈ K, ∀ t : ℝ, |t| ≤ τ → 0 < |t| → scale x ≤ δ * |t| →
      ∃ c ∈ strict, (x, t) ∈ image c)
    (hLocal : ∀ z : X × ℝ, z.1 ∈ K → |z.2| ≤ 1 / δ → |scale z.1 * z.2| ≤ τ →
      base z.1 = center → ∃ (V : Set (X × ℝ)) (charts : Finset C), IsOpen V ∧ z ∈ V ∧
        ∀ w ∈ V, w.1 ∈ K → |w.2| ≤ 1 / δ → |scale w.1 * w.2| ≤ τ →
          ∃ c ∈ charts, (w.1, scale w.1 * w.2) ∈ image c) :
    ∃ (U : Set Y) (charts : Finset C), IsOpen U ∧ center ∈ U ∧
      ∀ x ∈ K, base x ∈ U → ∀ t : ℝ, |t| ≤ τ → ∃ c ∈ charts, (x, t) ∈ image c := by
  classical
  obtain ⟨U, bounded, hU, hCenter, hBounded⟩ :=
    existsBoundedRatioChartCoverNearBaseFiber hK hBase hScale center (1 / δ) τ image hLocal
  refine ⟨U, strict ∪ bounded, hU, hCenter, fun x hx hBaseU t ht ↦ ?_⟩
  -- Outside the strict branch choose a bounded lift, including at height zero.
  by_cases hRatio : 0 < |t| ∧ scale x ≤ δ * |t|
  · obtain ⟨c, hc, hImage⟩ := hStrict x hx t ht hRatio.1 hRatio.2
    exact ⟨c, Finset.mem_union_left _ hc, hImage⟩
  · obtain ⟨r, hr, hLift⟩ := existsBoundedRatioOfNotStrict hδ hRatio
    rw [hLift] at ht ⊢
    obtain ⟨c, hc, hImage⟩ := hBounded x hx hBaseU r hr ht
    exact ⟨c, Finset.mem_union_right _ hc, hImage⟩

/-- Nearby vertical cylinder fibers lie in a closed
compact patch covered by the same chart images. -/
private lemma existsClosedVerticalCoverPatch {X Y C : Type*}
    [TopologicalSpace X] [T2Space X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {base : X → Y} (hBase : ContinuousOn base K)
    {center : Y} {U : Set Y} (hU : U ∈ 𝓝 center) {τ : ℝ}
    (image : C → Set (X × ℝ)) (charts : Finset C)
    (hCover : ∀ x ∈ K, base x ∈ U → ∀ t : ℝ, |t| ≤ τ → ∃ c ∈ charts, (x, t) ∈ image c) :
    ∃ (patch : Set (X × ℝ)) (V : Set Y), IsClosed patch ∧ IsCompact patch ∧
      patch ⊆ K ×ˢ Set.Icc (-τ) τ ∧ IsOpen V ∧ center ∈ V ∧
      (∀ x ∈ K, base x ∈ V → ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ patch) ∧
      ∀ z ∈ patch, ∃ c ∈ charts, z ∈ image c := by
  -- Keep the inverse image of a closed ball inside the neighborhood of coverage.
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hU
  let B := Metric.closedBall center (r / 2)
  let K' := K ∩ base ⁻¹' B
  have hClosed : IsClosed K' :=
    hBase.preimage_isClosed_of_isClosed hK.isClosed Metric.isClosed_closedBall
  have hCompact : IsCompact K' := hK.of_isClosed_subset hClosed Set.inter_subset_left
  have hBU : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
  refine ⟨K' ×ˢ Set.Icc (-τ) τ, Metric.ball center (r / 2),
    hClosed.prod isClosed_Icc, hCompact.prod isCompact_Icc, fun z hz ↦ ⟨hz.1.1, hz.2⟩,
    Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr), ?_, ?_⟩
  · exact fun x hx hxV t ht ↦ ⟨⟨hx, Metric.ball_subset_closedBall hxV⟩, abs_le.mp ht⟩
  · exact fun z hz ↦ hCover z.1 hz.1.1 (hBU hz.1.2) z.2 (abs_le.mpr hz.2)

/-- A compact orthant core on which finitely many analytic units
are nonzero extends to a chart carrying all of their monomial factorizations. -/
private lemma existsMonomialUnitCoreChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k a : ℕ} {P : Type*} [Finite P]
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (coordinates : MixedAxes (Fin a) (Fin k) → E)
    {W : Set (MixedAxes (Fin a) (Fin k))} (hW : IsOpen W)
    (hCoord : AnalyticOnNhd ℝ coordinates W)
    (test : P → E → ℝ) (unit : P → MixedAxes (Fin a) (Fin k) → ℝ)
    (exponent : P → Fin n → ℝ) (hExponent : ∀ i, 0 ≤ exponent i)
    (hAnalytic : ∀ i, AnalyticOnNhd ℝ (unit i) W)
    {K U : Set (MixedAxes (Fin n) (Fin k))} (hK : IsCompact K) (hU : IsOpen U)
    (hCore : K ⊆ U ∩ {y | 0 ≤ y.1})
    (hFeature : Set.MapsTo (monomialFeatureLift powers) K W)
    (hNonzero : ∀ i y, y ∈ K → unit i (monomialFeatureLift powers y) ≠ 0)
    (hFactor : ∀ i y, y ∈ U ∩ {y | 0 ≤ y.1} → monomialFeatureLift powers y ∈ W →
      test i (coordinates (monomialFeatureLift powers y)) =
        unit i (monomialFeatureLift powers y) * ∏ j, y.1 j ^ exponent i j) :
    ∃ (chart : MixedFeatureChart E)
      (core : Set (MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim))),
      IsCompact core ∧ core ⊆ chart.domain ∧ chart.generalizedDim = n ∧ chart.ordinaryDim = k ∧
      (∀ i, Nonempty (MixedFeatureFactor chart (test i))) ∧
      chart.eval '' core = (coordinates ∘ monomialFeatureLift powers) '' K ∧
      chart.eval '' chart.domain ⊆
        (coordinates ∘ monomialFeatureLift powers) '' (U ∩ {y | 0 ≤ y.1}) := by
  -- Open up the nonzero conditions before choosing an enclosure; the cube bounds stay on the core.
  let W' := W ∩ ⋂ i, {z | unit i z ≠ 0}
  have hOpen (i : P) : IsOpen (W ∩ {z | unit i z ≠ 0}) :=
    (hAnalytic i).continuousOn.isOpen_inter_preimage hW isOpen_ne
  have hW' : IsOpen W' := by
    have hSet : W' = W ∩ ⋂ i, W ∩ {z | unit i z ≠ 0} := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1, Set.mem_iInter.mpr fun i ↦ ⟨hz.1, Set.mem_iInter.mp hz.2 i⟩⟩
      · intro hz
        exact ⟨hz.1, Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter.mp hz.2 i).2⟩
    rw [hSet]
    exact hW.inter (isOpen_iInter_of_finite hOpen)
  have hFeature' (y) (hy : y ∈ K) : monomialFeatureLift powers y ∈ W' :=
    ⟨hFeature hy, Set.mem_iInter.mpr fun i ↦ hNonzero i y hy⟩
  let O := U ∩ monomialFeatureLift powers ⁻¹' W'
  have hO : IsOpen O := hU.inter (hW'.preimage (continuous_monomialFeatureLift hPowers))
  have hKO : K ⊆ O := fun y hy ↦ ⟨(hCore hy).1, hFeature' y hy⟩
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  let orthant : Set (MixedAxes (Fin n) (Fin k)) := {y | 0 ≤ y.1}
  let chart : MixedFeatureChart E :=
    { generalizedDim := n
      ordinaryDim := k
      featureCount := a
      powers := powers
      powers_nonneg := hPowers
      openDomain := interior L
      isOpen_openDomain := isOpen_interior
      enclosure := L ∩ orthant
      isCompact_enclosure := hL.inter_right (isClosed_Ici.preimage continuous_fst)
      enclosure_nonneg := fun _ hy ↦ hy.2
      domain_subset := fun _ hy ↦ ⟨interior_subset hy.1, hy.2⟩
      featureOpen := W'
      isOpen_featureOpen := hW'
      mapsTo_featureOpen := fun _ hy ↦ (hLO hy.1).2
      coordinates := coordinates
      analytic_coordinates := hCoord.mono Set.inter_subset_left }
  refine ⟨chart, K, hK, fun y hy ↦ ⟨hKL hy, (hCore hy).2⟩, rfl, rfl, ?_, rfl, ?_⟩
  · -- The defining factor identities hold on the enlarged domain, not merely on the core.
    intro i
    refine ⟨⟨false, exponent i, hExponent i, unit i, (hAnalytic i).mono Set.inter_subset_left,
      fun _ hy ↦ Set.mem_iInter.mp (hLO hy.1).2.2 i, ?_⟩⟩
    intro y hy
    have hValid := hLO (interior_subset hy.1)
    exact hFactor i y ⟨hValid.1, hy.2⟩ hValid.2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, ⟨(hLO (interior_subset hy.1)).1, hy.2⟩, rfl⟩

/-- Evaluation of a vertical comparison substitution with
a fixed sign on its first coordinate. -/
private noncomputable def signedVerticalComparison {n k : ℕ}
    (powers : Fin (n + 1) → Fin (n + 1) → ℝ) (sign : ℝ)
    (y : MixedAxes (Fin (n + 1)) (Fin k)) : MixedAxes (Fin n) (Fin k) × ℝ :=
  let x := monomialFeatureLift powers y
  ((fun i ↦ x.1 i.succ, x.2), sign * x.1 0)

/-- A signed strict-ratio comparison core gives a physical
chart factoring a prepared vertical expansion and its base coordinates. -/
private lemma existsStrictRatioUnitChart {n k a degree : ℕ} (degrees : Finset ℕ)
    (hDegree : ∀ i ∈ degrees, i < degree) (base : Fin a → Fin n → ℝ)
    (hBase : ∀ i j, 0 ≤ base i j) (powers : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hPowers : ∀ i j, 0 ≤ powers i j)
    (least : Fin n → ℝ) (residual : ℕ → Fin n → ℝ) (hResidual : ∀ i, 0 ≤ residual i)
    (ratio : Fin (n + 1) → ℝ) (hRatio : 0 ≤ ratio) {sign δ : ℝ}
    (hSign : |sign| = 1) (hδ : δ ≤ 1)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (leading : MixedAxes (Fin a) (Fin k) × ℝ → ℝ) (lower : ℕ → MixedAxes (Fin a) (Fin k) → ℝ)
    {W : Set (MixedAxes (Fin a) (Fin k) × ℝ)} (hW : IsOpen W)
    (hLeading : AnalyticOnNhd ℝ leading W)
    (hLower : ∀ i ∈ degrees, AnalyticOnNhd ℝ (lower i) (Prod.fst '' W))
    {U : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hU : IsOpen U)
    (hExpansion : ∀ x t, (x, t) ∈ U → 0 ≤ x.1 →
      test (x, t) = t ^ degree * leading (monomialFeatureLift base x, t) +
        ∑ i ∈ degrees, t ^ i *
          ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i j) ^ (degree - i) *
            lower i (monomialFeatureLift base x))
    (hBalance : ∀ (y : MixedAxes (Fin (n + 1)) (Fin k)), 0 ≤ y.1 →
      (∏ j, (signedVerticalComparison powers sign y).1.1 j ^ least j) =
        (monomialFeatureLift powers y).1 0 * ∏ j, y.1 j ^ ratio j)
    {K : Set (MixedAxes (Fin (n + 1)) (Fin k))} (hK : IsCompact K)
    (hCore : ∀ y ∈ K, let x := signedVerticalComparison powers sign y
      let z := (monomialFeatureLift base x.1, x.2)
      y.1 ∈ Set.Icc 0 1 ∧ x ∈ U ∧ z ∈ W ∧ (∏ j, y.1 j ^ ratio j) ≤ δ ∧
        δ * ∑ i ∈ degrees, |lower i z.1| < |leading z|) :
    ∃ (chart : MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
      (core : Set (MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim))),
      IsCompact core ∧ core ⊆ chart.domain ∧ chart.generalizedDim = n + 1 ∧ chart.ordinaryDim = k ∧
      Nonempty (MixedFeatureFactor chart test) ∧
      (∀ i : Fin n, Nonempty (MixedFeatureFactor chart (fun x ↦ x.1.1 i))) ∧
      chart.eval '' core = signedVerticalComparison powers sign '' K ∧
      chart.eval '' chart.domain ⊆ U ∩ {x | 0 ≤ x.1.1} := by
  classical
  -- Read the ratio, residual monomials and the base features in one analytic tuple.
  let slot := Fintype.equivFin (Option ↑degrees)
  let extra (i : Fin (Fintype.card (Option ↑degrees))) (j : Fin (n + 1)) :=
    (slot.symm i).elim (ratio j) (fun d ↦ ∑ l : Fin n, residual d.val l * powers l.succ j)
  have hExtra (i j) : 0 ≤ extra i j := by
    dsimp only [extra]
    cases slot.symm i with
    | none => exact hRatio j
    | some d => exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hResidual d.val l) (hPowers l.succ j)
  obtain ⟨count, rows, readBase, readPhysical, readExtra, hRows, hReadBase, hReadPhysical,
    hReadExtra, hRead⟩ := exists_vertical_comparison_feature_map (k := k) base hBase powers hPowers
      extra hExtra
  let coordinates (z : MixedAxes (Fin count) (Fin k)) : MixedAxes (Fin n) (Fin k) × ℝ :=
    let x := readPhysical z
    ((fun i ↦ x.1 i.succ, x.2), sign * x.1 0)
  let leadInput (z : MixedAxes (Fin count) (Fin k)) := (readBase z, (coordinates z).2)
  let residualValue (i : ℕ) (z : MixedAxes (Fin count) (Fin k)) :=
    if hi : i ∈ degrees then readExtra z (slot (some ⟨i, hi⟩)) else 0
  let ratioValue (z : MixedAxes (Fin count) (Fin k)) := readExtra z (slot none)
  let signedUnit (z : MixedAxes (Fin count) (Fin k)) := sign ^ degree * leading (leadInput z) +
    ∑ i ∈ degrees, (ratioValue z * residualValue i z) ^ (degree - i) *
      (sign ^ i * lower i (readBase z))
  let bank : Option (Fin n) → (MixedAxes (Fin n) (Fin k) × ℝ → ℝ) :=
    fun i ↦ i.elim test (fun j x ↦ x.1.1 j)
  let units : Option (Fin n) → MixedAxes (Fin count) (Fin k) → ℝ :=
    fun i ↦ i.elim signedUnit (fun _ _ ↦ 1)
  let exponent (i : Option (Fin n)) (j : Fin (n + 1)) :=
    i.elim (powers 0 j * (degree : ℝ)) (fun l ↦ powers l.succ j)
  have hExponent (i : Option (Fin n)) : 0 ≤ exponent i := by
    cases i with
    | none => exact fun j ↦ mul_nonneg (hPowers 0 j) (Nat.cast_nonneg _)
    | some i => exact hPowers i.succ
  have hCoord (z) : AnalyticAt ℝ coordinates z := by
    refine ((AnalyticAt.pi fun i ↦ ?_).prod (analyticAt_snd.comp (hReadPhysical z))).prod ?_
    · exact (analyticAt_mixedFeatureProjection i.succ _).comp (hReadPhysical z)
    · exact analyticAt_const.mul ((analyticAt_mixedFeatureProjection 0 _).comp (hReadPhysical z))
  have hLeadInput (z) : AnalyticAt ℝ leadInput z :=
    (hReadBase z).prod (analyticAt_snd.comp (hCoord z))
  let F := leadInput ⁻¹' W
  have hOpen : IsOpen F := hW.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (hLeadInput z).continuousAt)
  have hUnits (i) : AnalyticOnNhd ℝ (units i) F := by
    intro z hz
    cases i with
    | some i => exact analyticAt_const
    | none =>
      refine (analyticAt_const.mul ((hLeading _ hz).comp (hLeadInput z))).add ?_
      refine Finset.analyticAt_fun_sum _ fun d hd ↦ ?_
      have hExtraAt (j) : AnalyticAt ℝ (fun z ↦ readExtra z j) z :=
        ((ContinuousLinearMap.proj j :
          (Fin (Fintype.card (Option ↑degrees)) → ℝ) →L[ℝ] ℝ).analyticAt _).comp (hReadExtra z)
      have hRes : AnalyticAt ℝ (residualValue d) z := by
        simpa only [residualValue, dite_eq_left hd] using hExtraAt (slot (some ⟨d, hd⟩))
      have hAt : AnalyticAt ℝ (lower d) (readBase z) :=
        hLower d hd _ ⟨leadInput z, hz, rfl⟩
      have hCoeff := hAt.comp (hReadBase z)
      exact (((hExtraAt (slot none)).mul hRes).pow _).mul (analyticAt_const.mul hCoeff)
  let eval := coordinates ∘ monomialFeatureLift rows
  have hEval (y) (hy : 0 ≤ y.1) : eval y = signedVerticalComparison powers sign y := by
    unfold eval coordinates signedVerticalComparison
    simp only [Function.comp_apply, (hRead y hy).2.1]
  have hLeadEval (y) (hy : 0 ≤ y.1) :
      leadInput (monomialFeatureLift rows y) = (monomialFeatureLift base (eval y).1, (eval y).2) := by
    have hBaseEq : monomialFeatureLift base (eval y).1 =
        monomialFeatureLift base (signedVerticalComparison powers sign y).1 := by
      rw [hEval y hy]
    exact Prod.ext ((hRead y hy).1.trans hBaseEq.symm) rfl
  have hRatioEval (y) (hy : 0 ≤ y.1) : ratioValue (monomialFeatureLift rows y) =
      ∏ j, y.1 j ^ ratio j := by
    dsimp only [ratioValue]
    rw [(hRead y hy).2.2]
    simp only [monomialFeatureLift, extra, Equiv.symm_apply_apply, Option.elim_none]
  have hResidualEval (y) (hy : 0 ≤ y.1) (i : ℕ) (hi : i ∈ degrees) :
      residualValue i (monomialFeatureLift rows y) = ∏ j, (eval y).1.1 j ^ residual i j := by
    dsimp only [residualValue]
    rw [dite_eq_left hi, (hRead y hy).2.2, hEval y hy]
    simp only [monomialFeatureLift, extra,
      signedVerticalComparison, Equiv.symm_apply_apply, Option.elim_some]
    let extend : Fin (n + 1) → ℝ := Fin.cons 0 (residual i)
    have hExtend : 0 ≤ extend := Fin.cases le_rfl (hResidual i)
    have hSub := monomial_cone_substitution (fun j l ↦ hPowers l j) hy hExtend
    simpa only [Fin.prod_univ_succ, Fin.sum_univ_succ, extend, Fin.cons_zero, Fin.cons_succ,
      Real.rpow_zero, one_mul, zero_mul, zero_add] using hSub.symm
  -- The admissible open domain is determined by evaluation, not by the strict inequality.
  let V := eval ⁻¹' U
  have hV : IsOpen V := hU.preimage ((continuous_iff_continuousAt.mpr fun z ↦
    (hCoord z).continuousAt).comp (continuous_monomialFeatureLift hRows))
  have hKInside : K ⊆ V ∩ {y | 0 ≤ y.1} := by
    intro y hy
    obtain ⟨hY, hValid, _, _, _⟩ := hCore y hy
    have hMem : eval y ∈ U := (hEval y hY.1).symm ▸ hValid
    exact ⟨hMem, hY.1⟩
  have hKFeature : Set.MapsTo (monomialFeatureLift rows) K F := by
    intro y hy
    obtain ⟨hY, _, hFeature, _, _⟩ := hCore y hy
    have hEq := hLeadEval y hY.1
    rw [hEval y hY.1] at hEq
    have hMem : leadInput (monomialFeatureLift rows y) ∈ W := hEq.symm ▸ hFeature
    exact hMem
  have hUnitNe (i y) (hy : y ∈ K) : units i (monomialFeatureLift rows y) ≠ 0 := by
    cases i with
    | some i => exact one_ne_zero
    | none =>
      obtain ⟨hY, _, _, hBound, hMargin⟩ := hCore y hy
      let z := monomialFeatureLift rows y
      have hInput := hLeadEval y hY.1
      rw [hEval y hY.1] at hInput
      have hAbs : |ratioValue z| ≤ δ := by
        rw [hRatioEval y hY.1, abs_of_nonneg (monomial_mem_unitInterval hRatio hY).1]
        exact hBound
      have hXCube : (eval y).1.1 ∈ Set.Icc 0 1 := by
        rw [hEval y hY.1]
        exact ⟨fun j ↦ (monomial_mem_unitInterval (hPowers j.succ) hY).1,
          fun j ↦ (monomial_mem_unitInterval (hPowers j.succ) hY).2⟩
      have hRes (i) (hi : i ∈ degrees) : residualValue i z ∈ Set.Icc 0 1 := by
        -- Only the final unit test uses the bound on residual monomials.
        rw [hResidualEval y hY.1 i hi]
        exact monomial_mem_unitInterval (hResidual i) hXCube
      have hFirst : readBase z = (leadInput z).1 := rfl
      refine signedStrictRatioUnit_ne_zero degrees hDegree hSign hAbs hδ
        (fun i ↦ residualValue i z) (fun i ↦ lower i (readBase z)) hRes ?_
      rw [hFirst, hInput]
      exact hMargin
  have hFactor (i y) (hy : y ∈ V ∩ {y | 0 ≤ y.1}) (_ : monomialFeatureLift rows y ∈ F) :
      bank i (eval y) = units i (monomialFeatureLift rows y) * ∏ j, y.1 j ^ exponent i j := by
    cases i with
    | some i =>
      have hEvalCoord := congrArg (fun x : MixedAxes (Fin n) (Fin k) × ℝ ↦ x.1.1 i) (hEval y hy.2)
      exact hEvalCoord.trans (one_mul _).symm
    | none =>
      have hBasePos : 0 ≤ (eval y).1.1 := by
        rw [hEval y hy.2]
        intro j
        simp only [signedVerticalComparison, monomialFeatureLift, Pi.zero_apply]
        exact Finset.prod_nonneg (s := Finset.univ) fun l _ ↦
          Real.rpow_nonneg (hy.2 l) (powers j.succ l)
      have hScale := hBalance y hy.2
      rw [← hEval y hy.2, ← hRatioEval y hy.2] at hScale
      let s := (monomialFeatureLift powers y).1 0
      let z := monomialFeatureLift rows y
      have hT : (eval y).2 = sign * s := congrArg Prod.snd (hEval y hy.2)
      have hMonomial (d : ℕ) (hd : d ∈ degrees) :
          (∏ j, (eval y).1.1 j ^ least j) * (∏ j, (eval y).1.1 j ^ residual d j) =
            s * (ratioValue z * residualValue d z) := by
        rw [hScale, hResidualEval y hy.2 d hd, mul_assoc]
      have hPow : s ^ degree = ∏ j, y.1 j ^ exponent none j := by
        have hs : s = ∏ j, y.1 j ^ powers 0 j := rfl
        rw [hs]
        calc
          (∏ j, y.1 j ^ powers 0 j) ^ degree = ∏ j, (y.1 j ^ powers 0 j) ^ degree :=
            (Finset.prod_pow _ _ _).symm
          _ = _ := Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul_natCast (hy.2 j) _ _).symm
      have hExpansionHere := hExpansion (eval y).1 (eval y).2 hy.1 hBasePos
      have hBaseEval : readBase z = monomialFeatureLift base (eval y).1 :=
        congrArg Prod.fst (hLeadEval y hy.2)
      rw [← hLeadEval y hy.2, ← hBaseEval, hT] at hExpansionHere
      calc
        bank none (eval y) = test ((eval y).1, sign * s) := congrArg test (Prod.ext rfl hT)
        _ = _ := hExpansionHere.trans
          ((strictRatioExpansionFactor degrees hDegree _ _ _ hMonomial).trans
            ((congrArg (· * signedUnit z) hPow).trans (mul_comm _ _)))
  obtain ⟨chart, core, hCompact, hInside, hg, ho, hFactors, hImage, hDom⟩ :=
    existsMonomialUnitCoreChart rows hRows coordinates hOpen (fun z _ ↦ hCoord z)
      bank units exponent hExponent hUnits hK hV hKInside hKFeature hUnitNe hFactor
  refine ⟨chart, core, hCompact, hInside, hg, ho, hFactors none, fun i ↦ hFactors (some i), ?_, ?_⟩
  · rw [hImage]
    exact Set.image_congr fun y hy ↦ hEval y (hKInside hy).2
  · -- Every image point has nonnegative base coordinates by the signed substitution.
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hDom hx
    have hPos : 0 ≤ (eval y).1.1 := by
      rw [hEval y hy.2]
      intro i
      exact Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ Real.rpow_nonneg (hy.2 j) (powers i.succ j)
    exact ⟨hy.1, hPos⟩

/-- A prepared expansion on a compact base core has a
finite, dimension-preserving strict-ratio chart cover with the base coordinate factors. -/
private lemma existsStrictRatioChartCover {n k a degree : ℕ} (degrees : Finset ℕ)
    (hDegree : ∀ i ∈ degrees, i < degree) (base : Fin a → Fin n → ℝ) (hBase : ∀ i j, 0 ≤ base i j)
    (least : Fin n → ℝ) (hLeast : 0 ≤ least) (residual : ℕ → Fin n → ℝ)
    (hResidual : ∀ i, 0 ≤ residual i) {δ τ : ℝ} (hδ : δ < 1) (hτ : τ ≤ 1)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (leading : MixedAxes (Fin a) (Fin k) × ℝ → ℝ) (lower : ℕ → MixedAxes (Fin a) (Fin k) → ℝ)
    {W : Set (MixedAxes (Fin a) (Fin k) × ℝ)} (hW : IsOpen W)
    (hLeading : AnalyticOnNhd ℝ leading W)
    (hLower : ∀ i ∈ degrees, AnalyticOnNhd ℝ (lower i) (Prod.fst '' W))
    {U : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hU : IsOpen U)
    (hExpansion : ∀ x t, (x, t) ∈ U → 0 ≤ x.1 →
      test (x, t) = t ^ degree * leading (monomialFeatureLift base x, t) +
        ∑ i ∈ degrees, t ^ i *
          ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i j) ^ (degree - i) *
            lower i (monomialFeatureLift base x))
    {K : Set (MixedAxes (Fin n) (Fin k))} (hK : IsCompact K)
    (hCube : ∀ x ∈ K, x.1 ∈ Set.Icc 0 1)
    (hMargin : ∀ x ∈ K, ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ U ∧ (monomialFeatureLift base x, t) ∈ W ∧
      δ * ∑ i ∈ degrees, |lower i (monomialFeatureLift base x)| <
        |leading (monomialFeatureLift base x, t)|) :
    ∃ (B : Type) (_ : Finite B) (chart : B → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
      (core : ∀ b, Set (MixedAxes (Fin (chart b).generalizedDim) (Fin (chart b).ordinaryDim))),
      (∀ b, IsCompact (core b) ∧ core b ⊆ (chart b).domain ∧
        (chart b).generalizedDim = n + 1 ∧ (chart b).ordinaryDim = k ∧
        Nonempty (MixedFeatureFactor (chart b) test) ∧
        (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart b) (fun x ↦ x.1.1 i))) ∧
        (chart b).eval '' (chart b).domain ⊆ U ∩ {x | 0 ≤ x.1.1}) ∧
      ∀ x ∈ K, ∀ t : ℝ, 0 < |t| → |t| ≤ τ → (∏ i, x.1 i ^ least i) ≤ δ * |t| →
        ∃ b, (x, t) ∈ (chart b).eval '' core b := by
  classical
  obtain ⟨B, hB, powers, ratio, core, hPowers, hRatio, hCore, hInside, hBalance, hCover⟩ :=
    exists_signed_strict_ratio_comparison_parents hLeast hK hCube hδ hτ
  let sign (b : Bool) : ℝ := cond b 1 (-1)
  have hSign (b : Bool) : |sign b| = 1 := by
    cases b
    · exact (abs_neg (1 : ℝ)).trans abs_one
    · exact abs_one
  -- Each comparison cone contributes two charts with the same compact lift core.
  have hChart (j : B × Bool) := existsStrictRatioUnitChart degrees hDegree base hBase
    (powers j.1) (hPowers j.1) least residual hResidual (ratio j.1) (hRatio j.1)
    (hSign j.2) hδ.le test leading lower hW hLeading hLower hU hExpansion (hBalance j.1)
    (hCore j.1)
  have hValid (j : B × Bool) (y) (hy : y ∈ core j.1) :
      let x := signedVerticalComparison (powers j.1) (sign j.2) y
      let z := (monomialFeatureLift base x.1, x.2)
      y.1 ∈ Set.Icc 0 1 ∧ x ∈ U ∧ z ∈ W ∧ (∏ l, y.1 l ^ ratio j.1 l) ≤ δ ∧
        δ * ∑ i ∈ degrees, |lower i z.1| < |leading z| := by
    obtain ⟨hY, hBound, hBaseCore, hMagnitude⟩ := hInside j.1 y hy
    let x := signedVerticalComparison (powers j.1) (sign j.2) y
    have hAbs : |x.2| = (monomialFeatureLift (powers j.1) y).1 0 := by
      dsimp only [x, signedVerticalComparison]
      rw [abs_mul, hSign j.2, one_mul, abs_of_nonneg hMagnitude.1]
    obtain ⟨hUV, hWV, hMarginV⟩ := hMargin x.1 hBaseCore x.2 (hAbs.trans_le hMagnitude.2)
    exact ⟨hY, hUV, hWV, hBound, hMarginV⟩
  have hCharts (j : B × Bool) := hChart j (hValid j)
  choose chart patch hCompact hIn hg ho hTest hCoord hImage hDom using hCharts
  refine ⟨B × Bool, inferInstance, chart, patch,
      fun j ↦ ⟨hCompact j, hIn j, hg j, ho j, hTest j, hCoord j, hDom j⟩, ?_⟩
  intro x hx t ht htτ hStrict
  obtain ⟨b, y, hy, σ, hσ, hxEq, htEq⟩ := hCover x hx t ht htτ hStrict
  have hσabs : |σ| = |(1 : ℝ)| := hσ.trans abs_one.symm
  have hTag : ∃ tag : Bool, sign tag = σ := by
    rcases abs_eq_abs.mp hσabs with h | h
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩
  obtain ⟨tag, hTag⟩ := hTag
  refine ⟨(b, tag), ?_⟩
  rw [hImage (b, tag)]
  have hEval : signedVerticalComparison (powers b) (sign tag) y = (x, t) := by
    rw [hTag]
    exact Prod.ext hxEq htEq
  exact ⟨y, hy, hEval⟩

/-- A closed patch covered in split vertical coordinates
can be reinserted and composed through a shifted parent without changing the
child dimensions or dropping any inherited parent factors. -/
private lemma MixedFeatureChart.existsVerticalImageCoreCover {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ} (parent : MixedFeatureChart E)
    (keep : Fin n ≃ Fin parent.generalizedDim) (slot : Fin (k + 1) ≃ Fin parent.ordinaryDim)
    (test : E → ℝ) (residual : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (hTest : ∀ y ∈ parent.domain, test (parent.eval y) = residual (splitVerticalAxes keep slot y))
    {patch : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hClosed : IsClosed patch)
    (hPatch : patch ⊆ splitVerticalAxes keep slot '' parent.domain)
    (child : J → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
    (K : ∀ j, Set (MixedAxes (Fin (child j).generalizedDim) (Fin (child j).ordinaryDim)))
    (hCore : ∀ j, IsCompact (K j) ∧ K j ⊆ (child j).domain)
    (hCover : ∀ z ∈ patch, ∃ j, z ∈ (child j).eval '' K j)
    (hFactors : ∀ j, Nonempty (MixedFeatureFactor (child j) residual) ∧
      ∀ i : Fin n, Nonempty (MixedFeatureFactor (child j) (fun z ↦ z.1.1 i)))
    (hOrthant : ∀ j, (child j).eval '' (child j).domain ⊆ {z | 0 ≤ z.1.1})
    {inherited : Set (E → ℝ)} (hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g)) :
    ∃ (chart : J → MixedFeatureChart E)
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        (chart j).generalizedDim = (child j).generalizedDim ∧ (chart j).ordinaryDim = (child j).ordinaryDim ∧
        Nonempty (MixedFeatureFactor (chart j) test) ∧
        (∀ g ∈ inherited, Nonempty (MixedFeatureFactor (chart j) g)) ∧
        (chart j).eval '' (chart j).domain ⊆ parent.eval '' parent.domain) ∧
      ∀ z ∈ patch, ∃ j, parent.eval (joinVerticalAxes keep slot z) ∈ (chart j).eval '' core j := by
  classical
  let join := joinVerticalAxes keep slot
  let split := splitVerticalAxes keep slot
  let lift := split ⁻¹' patch
  let testOnParent := residual ∘ split
  -- Reindex every child in one direction and transport its entire factor interface.
  have hImage (j : J) := (child j).existsAnalyticImageCore (hCore j).1 (hCore j).2 join
    (analyticAtJoinVerticalAxes keep slot)
  choose C core hCompact hInside hg ho hCoreEval hDomainEval hFactor using hImage
  have hChildFactors (j : J) : Nonempty (MixedFeatureFactor (C j) testOnParent) ∧
      ∀ i : Fin parent.generalizedDim, Nonempty (MixedFeatureFactor (C j) (fun z ↦ z.1 i)) := by
    refine ⟨hFactor j residual testOnParent (fun y _ ↦ ?_) (hFactors j).1, fun i ↦ ?_⟩
    · exact congrArg residual (splitVerticalAxes_join keep slot y)
    · exact hFactor j _ _ (fun _ _ ↦ rfl) ((hFactors j).2 (keep.symm i))
  have hLift : lift ⊆ parent.domain := by
    intro y hy
    obtain ⟨z, hz, hEq⟩ := hPatch hy
    have hSame : z = y := (joinVerticalAxes_split keep slot z).symm.trans
      ((congrArg join hEq).trans (joinVerticalAxes_split keep slot y))
    exact hSame ▸ hz
  have hLiftCover (y) (hy : y ∈ lift) : ∃ j, y ∈ (C j).eval '' core j := by
    obtain ⟨j, hj⟩ := hCover (split y) hy
    exact ⟨j, (hCoreEval j).symm ▸ ⟨split y, hj, joinVerticalAxes_split keep slot y⟩⟩
  have hPos (j : J) (x) (hx : x ∈ (C j).domain) : 0 ≤ ((C j).eval x).1 := by
    have hImageMem : (C j).eval x ∈ join '' ((child j).eval '' (child j).domain) :=
      hDomainEval j ▸ Set.mem_image_of_mem _ hx
    obtain ⟨z, hz, hEq⟩ := hImageMem
    rw [← hEq]
    exact fun i ↦ hOrthant j hz (keep.symm i)
  have hScale (y) (hy : y ∈ parent.domain) :
      test (parent.eval y) = testOnParent y * ∏ i : Fin parent.generalizedDim, y.1 i ^ (0 : ℝ) := by
    simp only [Real.rpow_zero, Finset.prod_const_one, mul_one]
    exact hTest y hy
  -- Compose on the closed preimage of the patch; no scale is restored in this step.
  obtain ⟨chart, post, hChart, hPost⟩ := parent.exists_scaled_image_core_cover test testOnParent 0 le_rfl
    hScale (hClosed.preimage (continuousSplitVerticalAxes keep slot)) hLift C core
    (fun j ↦ ⟨hCompact j, hInside j⟩) hLiftCover hChildFactors hPos hInherited
  refine ⟨chart, post, ?_, ?_⟩
  · intro j
    obtain ⟨hK, hInside, _, hGen, hOrd, ht, hi, hDom⟩ := hChart j
    exact ⟨hK, hInside, hGen.trans (hg j), hOrd.trans (ho j), ht, hi, hDom⟩
  · intro z hz
    have hRoundTrip : split (join z) = z := splitVerticalAxes_join keep slot z
    have hSplitMem : split (join z) ∈ patch := by rwa [hRoundTrip]
    have hMem : join z ∈ lift := hSplitMem
    exact hPost _ ⟨join z, hMem, rfl⟩

/-- Scalar normalization in the base dimension factors a
finite analytic family on the mixed feature image of a relative neighborhood. -/
private lemma existsFactorizedFeatureBaseCover {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (center : MixedAxes (Fin n) (Fin k))
    (normalize : ∀ {n' k' a' : ℕ}, n' + k' ≤ n + k →
      ∀ (rows : Fin a' → Fin n' → ℝ), (∀ i j, 0 ≤ rows i j) →
      ∀ (y : MixedAxes (Fin n') (Fin k')), 0 ≤ y.1 →
      ∀ (g : MixedAxes (Fin a') (Fin k') → ℝ), AnalyticAt ℝ g (monomialFeatureLift rows y) →
        HasPhysicalChartCoverAt (g ∘ monomialFeatureLift rows) y Set.univ)
    (tests : Finset (MixedAxes (Fin a) (Fin k) → ℝ))
    (hTest : ∀ g ∈ tests, AnalyticAt ℝ g (monomialFeatureLift powers center))
    {U : Set (MixedAxes (Fin a) (Fin k))} (hU : U ∈ 𝓝 (monomialFeatureLift powers center)) :
    ∃ V : Set (MixedAxes (Fin n) (Fin k)), IsOpen V ∧ center ∈ V ∧
      ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin a) (Fin k)))
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        (∀ g ∈ tests, Nonempty (MixedFeatureFactor (chart j) g)) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k ∧
        (chart j).eval '' (chart j).domain ⊆ U ∩ monomialFeatureLift powers '' {y | 0 ≤ y.1}) ∧
      ∀ x ∈ V, 0 ≤ x.1 → ∃ j, monomialFeatureLift powers x ∈ (chart j).eval '' core j := by
  -- Restrict the initial chart to an open feature domain of simultaneous analyticity.
  let W := ⋂ g ∈ tests, {z | AnalyticAt ℝ g z}
  have hW : IsOpen W := isOpen_biInter_finset fun g _ ↦ isOpen_analyticAt ℝ g
  have hWCenter : monomialFeatureLift powers center ∈ W := Set.mem_iInter₂.mpr hTest
  have hNear : monomialFeatureLift powers ⁻¹' (W ∩ U) ∈ 𝓝 center :=
    (continuous_monomialFeatureLift hPowers).continuousAt (Filter.inter_mem (hW.mem_nhds hWCenter) hU)
  obtain ⟨radius, hRadius, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let O := Metric.ball center (radius / 2)
  let K := Metric.closedBall center (radius / 2) ∩ {y | 0 ≤ y.1}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hValid (y) (hy : y ∈ K) : monomialFeatureLift powers y ∈ W ∩ U :=
    hBall (Metric.closedBall_subset_ball (half_lt_self hRadius) hy.1)
  let parent : MixedFeatureChart (MixedAxes (Fin a) (Fin k)) :=
    { generalizedDim := n
      ordinaryDim := k
      featureCount := a
      powers := powers
      powers_nonneg := hPowers
      openDomain := O
      isOpen_openDomain := Metric.isOpen_ball
      enclosure := K
      isCompact_enclosure := hK
      enclosure_nonneg := fun _ hy ↦ hy.2
      domain_subset := fun _ hy ↦ ⟨Metric.ball_subset_closedBall hy.1, hy.2⟩
      featureOpen := W
      isOpen_featureOpen := hW
      mapsTo_featureOpen := fun y hy ↦ (hValid y hy).1
      coordinates := id
      analytic_coordinates := fun _ _ ↦ analyticAt_id }
  -- Use an inner core so refinement takes place strictly inside the parent domain.
  let V := Metric.ball center (radius / 4)
  let core := Metric.closedBall center (radius / 4) ∩ {y | 0 ≤ y.1}
  have hCore : IsCompact core :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hInside : core ⊆ parent.domain := by
    intro y hy
    have hGap : radius / 4 < radius / 2 := by linarith
    exact ⟨Metric.closedBall_subset_ball hGap hy.1, hy.2⟩
  have hEval (y) : parent.eval y = monomialFeatureLift powers y := rfl
  have hImage : parent.eval '' parent.domain ⊆ U ∩ monomialFeatureLift powers '' {y | 0 ≤ y.1} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hValid y (parent.domain_subset hy)).2, ⟨y, hy.2, (hEval y).symm⟩⟩
  have hTests (g) (hg : g ∈ tests) : AnalyticOnNhd ℝ g (parent.eval '' parent.domain) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hEval]
    exact Set.mem_iInter₂.mp (hValid y (parent.domain_subset hy)).1 g hg
  obtain ⟨count, chart, compactCore, hChart, hCover⟩ :=
    parent.existsFamilyCoreCoverOfScalarCovers hCore hInside (le_refl (n + k))
      normalize tests hTests
  have hFour : (0 : ℝ) < 4 := by norm_num
  have hPositive : 0 < radius / 4 := div_pos hRadius hFour
  refine ⟨V, Metric.isOpen_ball, Metric.mem_ball_self hPositive, count, chart, compactCore, ?_, ?_⟩
  · intro j
    obtain ⟨hCompact, hSub, hFactors, hDim, hParent⟩ := hChart j
    exact ⟨hCompact, hSub, hFactors, hDim, hParent.trans hImage⟩
  · intro x hx hxPos
    exact hCover _ ⟨x, ⟨Metric.ball_subset_closedBall hx, hxPos⟩, hEval x⟩

/-- Split ratio coordinates with the ratio in the `none` slot. -/
private def splitRatioInput {G I K : Type*} (e : G ≃ I)
    (z : MixedAxes G K × ℝ) : MixedAxes I (Option K) :=
  (z.1.1 ∘ e.symm, fun j ↦ j.elim z.2 z.1.2)

/-- Reindex the base of a modified point, retaining its height. -/
private def unsplitRatioOutput {G I K : Type*} (e : G ≃ I)
    (z : MixedAxes I K × ℝ) : MixedAxes G K × ℝ :=
  ((z.1.1 ∘ e, z.1.2), z.2)

/-- The prepared ratio modification keeps the base fixed. -/
private noncomputable def preparedRatioModification {G K : Type*} [Fintype G]
    (least : G → ℝ) (z : MixedAxes G K × ℝ) : MixedAxes G K × ℝ :=
  (z.1, (∏ i, z.1.1 i ^ least i) * z.2)

/-- Splitting axes is a continuous surjection on ratio parameters. -/
private lemma splitRatioInput_spec {G I K : Type*} (e : G ≃ I) :
    Continuous (splitRatioInput (K := K) e) ∧ Function.Surjective (splitRatioInput (K := K) e) := by
  -- Coordinate projections are continuous; rebuilding a parameter recovers every slot.
  constructor
  · refine Continuous.prodMk (continuous_pi fun i ↦ (continuous_apply (e.symm i)).comp
      (continuous_fst.comp continuous_fst)) (continuous_pi fun j ↦ ?_)
    cases j with
    | none => exact continuous_snd
    | some i => exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  · intro y
    refine ⟨((y.1 ∘ e, fun j ↦ y.2 (some j)), y.2 none),
      Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
    · simp only [splitRatioInput, Function.comp_apply, Equiv.apply_symm_apply]
    · cases j <;> rfl

/-- Splitting axes preserves every reindexed row product. -/
private lemma ratioRowProduct_splitRatioInput {G I K : Type*} [Fintype G] [Fintype I]
    (e : G ≃ I) (row : G → ℝ) (z : MixedAxes G K × ℝ) :
    (∏ i, (splitRatioInput e z).1 i ^ (row ∘ e.symm) i) = ∏ i, z.1.1 i ^ row i := by
  -- Pair each factor with the original coordinate it represents.
  exact Fintype.prod_equiv e.symm _ _ (fun _ ↦ rfl)

/-- Reindexing commutes with computing a ratio's modified height. -/
private lemma unsplitRatioModification {G I K : Type*} [Fintype G] [Fintype I]
    (e : G ≃ I) (least : G → ℝ) (z : MixedAxes G K × ℝ) :
    unsplitRatioOutput e (ratioModification (least ∘ e.symm) (splitRatioInput e z)) =
      preparedRatioModification least z := by
  -- Compare products by a bijection of indices, also at zero scale.
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) (congrArg (· * z.2) ?_)
  · simp only [unsplitRatioOutput, ratioModification, splitRatioInput, Function.comp_apply,
      Equiv.symm_apply_apply, preparedRatioModification]
  · exact ratioRowProduct_splitRatioInput e least z

/-- Dropping the signed ratio commutes with reindexing the base features. -/
private lemma ratioBaseFeatures_splitRatioInput {G I K B : Type*} [Fintype G] [Fintype I]
    (e : G ≃ I) (powers : B → G → ℝ) (z : MixedAxes G K × ℝ) :
    ratioBaseFeatures (fun b ↦ powers b ∘ e.symm) (splitRatioInput e z) =
      monomialFeatureLift powers z.1 := by
  -- Ordinary coordinates are unchanged and every feature uses the same product reindexing.
  exact Prod.ext (funext fun b ↦ ratioRowProduct_splitRatioInput e (powers b) z) rfl

/-- A balancing row with nonnegative exponents gives a continuous modification. -/
private lemma continuousRatioModification {G K : Type*} [Fintype G]
    {least : G → ℝ} (hLeast : 0 ≤ least) :
    Continuous (ratioModification (κ := K) least) := by
  -- Nonnegative powers ensure continuity even when a base coordinate vanishes.
  refine (continuous_fst.prodMk (continuous_pi fun j ↦ (continuous_apply (some j)).comp
    continuous_snd)).prodMk ((continuous_finsetProd _ fun i _ ↦ ?_).mul
    ((continuous_apply none).comp continuous_snd))
  exact (Real.continuous_rpow_const (hLeast i)).comp
    ((continuous_apply i).comp continuous_fst)

/-- Local compact-core chart covers of a prepared ratio image. -/
private def HasPreparedRatioPatch {n k : ℕ} (least : Fin n → ℝ)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ) (Ω : Set (MixedAxes (Fin n) (Fin k) × ℝ))
    (z : MixedAxes (Fin n) (Fin k) × ℝ) : Prop :=
  ∃ W : Set (MixedAxes (Fin n) (Fin k) × ℝ), IsOpen W ∧ z ∈ W ∧
    ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
      (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        Nonempty (MixedFeatureFactor (chart j) test) ∧
        (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart j) (fun y ↦ y.1.1 i))) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k + 1 ∧
        (chart j).eval '' (chart j).domain ⊆ Ω ∩ {y | 0 ≤ y.1.1}) ∧
      ∀ y ∈ W, 0 ≤ y.1.1 → ∃ j, preparedRatioModification least y ∈ (chart j).eval '' core j

/-- The reindexing of modified outputs is analytic. -/
private lemma analyticAtUnsplitRatioOutput {G I K : Type*} [Fintype G] [Fintype I] [Fintype K]
    (e : G ≃ I) (y : MixedAxes I K × ℝ) : AnalyticAt ℝ (unsplitRatioOutput e) y := by
  -- The output map consists entirely of coordinate projections.
  have hBase : AnalyticAt ℝ (fun w : MixedAxes I K × ℝ ↦ w.1) y := analyticAt_fst
  exact ((AnalyticAt.pi fun i ↦ (analyticAt_mixedFeatureProjection (e i) y.1).comp hBase).prod
    (analyticAt_snd.comp hBase)).prod analyticAt_snd

/-- An axis split transports a ratio cover, preserving its factors and cores. -/
private lemma existsRatioImageCoverOfAxisSplit {n k : ℕ} {I : Type} [Fintype I]
    (e : Fin n ≃ I) (least : Fin n → ℝ) (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    {z : MixedAxes (Fin n) (Fin k) × ℝ} {Ω : Set (MixedAxes (Fin n) (Fin k) × ℝ)}
    {W : Set (MixedAxes I (Option (Fin k)))} (hW : IsOpen W) (hz : splitRatioInput e z ∈ W)
    {count : ℕ} (chart : Fin count → MixedFeatureChart (MixedAxes I (Fin k) × ℝ))
    (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim)))
    (hChart : ∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
      Nonempty (MixedFeatureFactor (chart j) (test ∘ unsplitRatioOutput e)) ∧
      (∀ i : I, Nonempty (MixedFeatureFactor (chart j) (fun y ↦ y.1.1 i))) ∧
      (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k + 1 ∧
      (chart j).eval '' (chart j).domain ⊆ (unsplitRatioOutput e) ⁻¹' (Ω ∩ {y | 0 ≤ y.1.1}))
    (hCover : ∀ y ∈ W, 0 ≤ y.1 → ∃ j, ratioModification (least ∘ e.symm) y ∈ (chart j).eval '' core j) :
    HasPreparedRatioPatch least test Ω z := by
  classical
  -- Postcompose each chart once, using only its core, domain and factor interfaces.
  have hImage j := (chart j).existsAnalyticImageCore (hChart j).1 (hChart j).2.1
    (unsplitRatioOutput e) (analyticAtUnsplitRatioOutput e)
  choose image K hK hInside hGen hOrd hCoreImage hDomainImage hFactor using hImage
  refine ⟨splitRatioInput e ⁻¹' W, hW.preimage (splitRatioInput_spec e).1, hz, count, image, K, ?_, ?_⟩
  · intro j
    obtain ⟨_, _, ht, hi, hDim, hDomain⟩ := hChart j
    refine ⟨hK j, hInside j, hFactor j _ _ (fun _ _ ↦ rfl) ht,
      fun i ↦ hFactor j _ _ (fun _ _ ↦ rfl) (hi (e i)), ?_, ?_⟩
    · rwa [hGen j, hOrd j]
    · rw [hDomainImage j]
      rintro _ ⟨x, hx, rfl⟩
      exact hDomain hx
  · intro x hx hNonneg
    obtain ⟨j, hj⟩ := hCover (splitRatioInput e x) hx (fun i ↦ hNonneg (e.symm i))
    refine ⟨j, ?_⟩
    rw [hCoreImage j]
    exact ⟨_, hj, unsplitRatioModification e least x⟩

/-- At a zero balancing scale, a prepared expansion has a
bounded-ratio chart patch if its lower ordinary orders can be normalized. -/
private lemma existsPreparedBoundedRatioPatch {n k d i₀ : ℕ} {B : Type} [Fintype B]
    (powers : B → Fin n → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    (least : Fin n → ℝ) (hLeast : 0 ≤ least) (exponent : ℕ → Fin n → ℝ)
    (degrees : Finset ℕ) (hDeg : ∀ i ∈ degrees, i < d) (hi₀ : i₀ ∈ degrees)
    (hAttained : exponent i₀ = least) (hOrdered : ∀ i ∈ degrees, least ≤ exponent i)
    (lower : ℕ → MixedAxes B (Fin k) → ℝ) (leading : MixedAxes B (Fin k) × ℝ → ℝ)
    (z : MixedAxes (Fin n) (Fin k) × ℝ) (hz : 0 ≤ z.1.1)
    (hScale : (∏ j, z.1.1 j ^ least j) = 0)
    (hLower : ∀ i ∈ degrees, AnalyticAt ℝ (lower i) (monomialFeatureLift powers z.1))
    (hLeading : AnalyticAt ℝ leading (monomialFeatureLift powers z.1, 0))
    (hLive : lower i₀ (monomialFeatureLift powers z.1) ≠ 0)
    (hUnit : leading (monomialFeatureLift powers z.1, 0) ≠ 0)
    {Ω : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hΩ : IsOpen Ω) (hCenter : (z.1, 0) ∈ Ω)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (hExpansion : ∀ y ∈ Ω, 0 ≤ y.1.1 →
      test y = y.2 ^ (d + 1) * leading (monomialFeatureLift powers y.1, y.2) +
        ∑ i ∈ degrees, y.2 ^ i * (∏ j, y.1.1 j ^ exponent i j) ^ (d + 1 - i) *
          lower i (monomialFeatureLift powers y.1))
    (normalize : ∀ {m l : ℕ}, m + l = n + k + 1 →
      ∀ (rows : (B ⊕ Option ↑degrees) → Fin m → ℝ), (∀ a j, 0 ≤ rows a j) →
      ∀ (g : MixedAxes (B ⊕ Option ↑degrees) (Fin l) → ℝ),
      AnalyticAt ℝ g (monomialFeatureLift rows 0) → ∀ direction r, 0 < r → r < d + 1 →
      analyticOrderAt (fun t : ℝ ↦ g (monomialFeatureLift rows (mixedOrdinaryLine direction t))) 0 =
        (r : ℕ∞) → HasPhysicalChartCover (g ∘ monomialFeatureLift rows) Set.univ) :
    HasPreparedRatioPatch least test Ω z := by
  classical
  -- Promote exactly the positive axes and retain the zero axes in the generalized part.
  let zeros : Set (Fin n) := {j | z.1.1 j = 0}
  let η := (zerosᶜ : Set (Fin n))
  let m := Fintype.card zeros
  let number := Fintype.equivFin zeros
  let e : Fin n ≃ Fin m ⊕ η := (Equiv.Set.sumCompl zeros).symm.trans
    (Equiv.sumCongr number (Equiv.refl η))
  let positive (i : η) := z.1.1 (e.symm (.inr i))
  have hPos (i : η) : 0 < positive i := lt_of_le_of_ne (hz _) (Ne.symm i.property)
  let center := (splitRatioInput e z).2
  have hSplit : splitRatioInput e z = (Sum.elim (0 : Fin m → ℝ) positive, center) := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    cases i with
    | inl i => exact (number.symm i).property
    | inr i => rfl
  have hDim : m + Fintype.card (η ⊕ Option (Fin k)) = n + k + 1 := by
    have hCard := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option] at hCard ⊢
    omega
  let splitPowers (a : B) := powers a ∘ e.symm
  let splitLeast := least ∘ e.symm
  let splitExponent (i : ℕ) := exponent i ∘ e.symm
  let T := unsplitRatioOutput (K := Fin k) e
  let U := (T ∘ ratioModification splitLeast) ⁻¹' Ω
  have hBase : ratioBaseFeatures splitPowers (Sum.elim (0 : Fin m → ℝ) positive, center) =
      monomialFeatureLift powers z.1 := hSplit ▸ ratioBaseFeatures_splitRatioInput e powers z
  have hScaleSplit : (∏ j, Sum.elim (0 : Fin m → ℝ) positive j ^ splitLeast j) = 0 := by
    have hScaleAt : (∏ j, (splitRatioInput e z).1 j ^ splitLeast j) = 0 :=
      (ratioRowProduct_splitRatioInput e least z).trans hScale
    simpa only [hSplit] using hScaleAt
  have hCenterImage : preparedRatioModification least z = (z.1, 0) := by
    simp only [preparedRatioModification, hScale, zero_mul]
  have hT : Continuous T := continuous_iff_continuousAt.mpr fun y ↦
    (analyticAtUnsplitRatioOutput e y).continuousAt
  have hOpen : IsOpen U := hΩ.preimage (hT.comp (continuousRatioModification fun j ↦ hLeast (e.symm j)))
  have hU : U ∈ 𝓝 (Sum.elim (0 : Fin m → ℝ) positive, center) := by
    refine hOpen.mem_nhds (hSplit ▸ ?_)
    have hAt : T (ratioModification splitLeast (splitRatioInput e z)) = (z.1, 0) :=
      (unsplitRatioModification e least z).trans hCenterImage
    have hMem : T (ratioModification splitLeast (splitRatioInput e z)) ∈ Ω := hAt.symm ▸ hCenter
    exact hMem
  have hOrderedSplit (i) (hi : i ∈ degrees) : splitLeast ≤ splitExponent i :=
    fun j ↦ hOrdered i hi (e.symm j)
  have hPosBack (y : MixedAxes (Fin m ⊕ η) (Option (Fin k))) (hy : 0 ≤ y.1) :
      0 ≤ (T (ratioModification splitLeast y)).1.1 := fun j ↦ hy (e j)
  -- Transfer the prepared expansion on the entire validity locus, including its zero faces.
  have hExp (y) (hy : y ∈ U ∩ {y | 0 ≤ y.1}) :
      (test ∘ T) (ratioModification splitLeast y) = (ratioModification splitLeast y).2 ^ (d + 1) *
        leading (ratioBaseFeatures splitPowers y, (ratioModification splitLeast y).2) +
        ∑ i ∈ degrees, (ratioModification splitLeast y).2 ^ i *
          (∏ j, y.1 j ^ splitExponent i j) ^ (d + 1 - i) * lower i (ratioBaseFeatures splitPowers y) := by
    obtain ⟨x, rfl⟩ := (splitRatioInput_spec e).2 y
    have hModify : T (ratioModification splitLeast (splitRatioInput e x)) =
        preparedRatioModification least x := unsplitRatioModification e least x
    have hHeight : (ratioModification splitLeast (splitRatioInput e x)).2 =
        (preparedRatioModification least x).2 := congrArg Prod.snd hModify
    have hLift : ratioBaseFeatures splitPowers (splitRatioInput e x) =
        monomialFeatureLift powers x.1 := ratioBaseFeatures_splitRatioInput e powers x
    have hAt : preparedRatioModification least x ∈ Ω := hModify ▸ hy.1
    have hOrthant : 0 ≤ (preparedRatioModification least x).1.1 :=
      hModify ▸ hPosBack _ hy.2
    rw [Function.comp_apply, hModify, hHeight, hLift]
    rw [hExpansion _ hAt hOrthant]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hRow : (∏ j, (splitRatioInput e x).1 j ^ splitExponent i j) =
        ∏ j, x.1.1 j ^ exponent i j := ratioRowProduct_splitRatioInput e (exponent i) x
    rw [hRow]
    rfl
  -- Apply the order-drop theorem and retain its factors under the inverse relabeling.
  obtain ⟨W, hW, hw, count, chart, core, hChart, hCover⟩ :=
    existsBoundedRatioPatchOfOrderInduction positive hPos center splitPowers
      (fun a j ↦ hPowers a (e.symm j)) splitLeast (fun j ↦ hLeast (e.symm j)) splitExponent
      degrees hDeg hi₀ (congrArg (· ∘ e.symm) hAttained) hOrderedSplit lower leading
      (fun i hi ↦ hBase.symm ▸ hLower i hi) (hBase.symm ▸ hLeading) (hBase.symm ▸ hLive)
      (hBase.symm ▸ hUnit) hScaleSplit hU (test ∘ T) hExp (fun h ↦ normalize (h.trans hDim))
  refine existsRatioImageCoverOfAxisSplit e least test hW (hSplit.symm ▸ hw) chart core ?_ ?_
  · intro j
    obtain ⟨hK, hInside, ht, hCoord, hRank, hDom⟩ := hChart j
    refine ⟨hK, hInside, ht, hCoord, hRank.trans_eq hDim, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hDom hy
    exact ⟨hx.1, hPosBack _ hx.2⟩
  · intro y hy hn
    exact hCover _ ⟨y, ⟨hy, hn⟩, rfl⟩

/-- Strict and bounded ratio cores cover a single closed
patch over a neighborhood of the base center. -/
private lemma existsPreparedVerticalCorePatch {n k : ℕ} {Y J : Type}
    [MetricSpace Y] [Finite J]
    {K : Set (MixedAxes (Fin n) (Fin k))} (hK : IsCompact K)
    (hNonneg : ∀ x ∈ K, 0 ≤ x.1) {base : MixedAxes (Fin n) (Fin k) → Y}
    (hBase : ContinuousOn base K) (center : Y)
    (least : Fin n → ℝ) (hLeast : 0 ≤ least) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (Ω : Set (MixedAxes (Fin n) (Fin k) × ℝ))
    (strict : J → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
    (strictCore : ∀ j, Set (MixedAxes (Fin (strict j).generalizedDim) (Fin (strict j).ordinaryDim)))
    (hStrictCore : ∀ j, IsCompact (strictCore j) ∧ strictCore j ⊆ (strict j).domain ∧
      Nonempty (MixedFeatureFactor (strict j) test) ∧
      (∀ i : Fin n, Nonempty (MixedFeatureFactor (strict j) (fun y ↦ y.1.1 i))) ∧
      (strict j).generalizedDim + (strict j).ordinaryDim ≤ n + k + 1 ∧
      (strict j).eval '' (strict j).domain ⊆ Ω ∩ {y | 0 ≤ y.1.1})
    (hStrict : ∀ x ∈ K, ∀ t : ℝ, |t| ≤ τ → 0 < |t| → (∏ i, x.1 i ^ least i) ≤ δ * |t| →
      ∃ j, (x, t) ∈ (strict j).eval '' strictCore j)
    (hBounded : ∀ z : MixedAxes (Fin n) (Fin k) × ℝ, z.1 ∈ K → |z.2| ≤ 1 / δ →
      |(∏ i, z.1.1 i ^ least i) * z.2| ≤ τ → base z.1 = center →
      HasPreparedRatioPatch least test Ω z) :
    ∃ (patch : Set (MixedAxes (Fin n) (Fin k) × ℝ)) (V : Set Y),
      IsClosed patch ∧ IsCompact patch ∧ patch ⊆ K ×ˢ Set.Icc (-τ) τ ∧ IsOpen V ∧ center ∈ V ∧
      (∀ x ∈ K, base x ∈ V → ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ patch) ∧
      ∃ (A : Type) (_ : Finite A) (chart : A → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          Nonempty (MixedFeatureFactor (chart j) test) ∧
          (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart j) (fun y ↦ y.1.1 i))) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k + 1 ∧
          (chart j).eval '' (chart j).domain ⊆ Ω ∩ {y | 0 ≤ y.1.1}) ∧
        ∀ y ∈ patch, ∃ j, y ∈ (chart j).eval '' core j := by
  classical
  -- Index by pairs rather than charts: one chart may have several different compact cores.
  let E := MixedAxes (Fin n) (Fin k) × ℝ
  let P := Σ chart : MixedFeatureChart E,
    Set (MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim))
  let good (p : P) := IsCompact p.2 ∧ p.2 ⊆ p.1.domain ∧
    Nonempty (MixedFeatureFactor p.1 test) ∧
    (∀ i : Fin n, Nonempty (MixedFeatureFactor p.1 (fun y ↦ y.1.1 i))) ∧
    p.1.generalizedDim + p.1.ordinaryDim ≤ n + k + 1 ∧
    p.1.eval '' p.1.domain ⊆ Ω ∩ {y | 0 ≤ y.1.1}
  let C := {p : P // good p}
  let image (c : C) : Set E := c.val.1.eval '' c.val.2
  let strictPair (j : J) : C := ⟨⟨strict j, strictCore j⟩, hStrictCore j⟩
  let hStrictFinite := Set.finite_range strictPair
  let strictFinset := hStrictFinite.toFinset
  have hStrictCover (x) (hx : x ∈ K) (t : ℝ) (ht : |t| ≤ τ) (hp : 0 < |t|)
      (hs : (∏ i, x.1 i ^ least i) ≤ δ * |t|) :
      ∃ c ∈ strictFinset, (x, t) ∈ image c := by
    obtain ⟨j, hj⟩ := hStrict x hx t ht hp hs
    exact ⟨strictPair j, hStrictFinite.mem_toFinset.mpr (Set.mem_range_self j), hj⟩
  let scale (x : MixedAxes (Fin n) (Fin k)) := ∏ i, x.1 i ^ least i
  have hScale : Continuous scale := continuous_finsetProd _ fun i _ ↦
    (Real.continuous_rpow_const (hLeast i)).comp ((continuous_apply i).comp continuous_fst)
  have hLocal (z : E) (hz : z.1 ∈ K) (hr : |z.2| ≤ 1 / δ)
      (ht : |scale z.1 * z.2| ≤ τ) (hc : base z.1 = center) :
      ∃ (W : Set E) (charts : Finset C), IsOpen W ∧ z ∈ W ∧
        ∀ w ∈ W, w.1 ∈ K → |w.2| ≤ 1 / δ → |scale w.1 * w.2| ≤ τ →
          ∃ c ∈ charts, (w.1, scale w.1 * w.2) ∈ image c := by
    obtain ⟨W, hW, hzW, count, chart, core, hCore, hCover⟩ := hBounded z hz hr ht hc
    let pair (j : Fin count) : C := ⟨⟨chart j, core j⟩, hCore j⟩
    let hFinite := Set.finite_range pair
    refine ⟨W, hFinite.toFinset, hW, hzW, fun w hw hwK _ _ ↦ ?_⟩
    obtain ⟨j, hj⟩ := hCover w hw (hNonneg _ hwK)
    exact ⟨pair j, hFinite.mem_toFinset.mpr (Set.mem_range_self j), hj⟩
  -- First select the finite family along the compact fiber, then restrict to a closed patch.
  obtain ⟨U, charts, hU, hCenter, hCover⟩ := existsRatioChartCoverNearBaseFiber
    hK hBase hScale.continuousOn center hδ τ image strictFinset hStrictCover hLocal
  obtain ⟨patch, V, hClosed, hCompact, hSub, hV, hVCenter, hVHeight, hPatchCover⟩ :=
    existsClosedVerticalCoverPatch hK hBase (hU.mem_nhds hCenter) image charts hCover
  refine ⟨patch, V, hClosed, hCompact, hSub, hV, hVCenter, hVHeight, ↑charts, inferInstance,
    fun c ↦ c.val.val.1, fun c ↦ c.val.val.2, fun c ↦ c.val.property, ?_⟩
  intro y hy
  obtain ⟨c, hc, hcy⟩ := hPatchCover y hy
  exact ⟨⟨c, hc⟩, hcy⟩

/-- On the orthant, adding nonnegative rows multiplies
their monomials without excluding zero coordinates. -/
private lemma prodRpowAddRows {I : Type*} [Fintype I] {x first second : I → ℝ}
    (hx : 0 ≤ x) (hFirst : 0 ≤ first) (hSecond : 0 ≤ second) :
    (∏ i, x i ^ (first + second) i) = (∏ i, x i ^ first i) * ∏ i, x i ^ second i := by
  -- This power identity holds on the boundary because both exponent rows are nonnegative.
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_add_of_nonneg (hx i) (hFirst i) (hSecond i)

/-- On a compact prepared cylinder with a live attained
coefficient, smaller-order normalization gives finite chart cores near the center fiber. -/
private lemma existsPreparedLiveVerticalCorePatch {n k a d i₀ : ℕ} {Y : Type} [MetricSpace Y]
    {K : Set (MixedAxes (Fin n) (Fin k))} (hK : IsCompact K)
    (hCube : ∀ x ∈ K, x.1 ∈ Set.Icc 0 1) {base : MixedAxes (Fin n) (Fin k) → Y}
    (hBase : ContinuousOn base K) (center : Y)
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (least : Fin n → ℝ) (hLeast : 0 ≤ least) (residual : ℕ → Fin n → ℝ)
    (hResidual : ∀ i, 0 ≤ residual i) (hAttained : residual i₀ = 0)
    (degrees : Finset ℕ) (hDegree : ∀ i ∈ degrees, i < d) (hi₀ : i₀ ∈ degrees)
    (lower : ℕ → MixedAxes (Fin a) (Fin k) → ℝ) (leading : MixedAxes (Fin a) (Fin k) × ℝ → ℝ)
    (hLive : ∀ x ∈ K, lower i₀ (monomialFeatureLift powers x) ≠ 0)
    (hVan : ∀ x ∈ K, base x = center → lower i₀ (monomialFeatureLift powers x) *
      ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i₀ j) ^ (d + 1 - i₀) = 0)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1)
    {W : Set (MixedAxes (Fin a) (Fin k) × ℝ)} (hW : IsOpen W)
    (hLeading : AnalyticOnNhd ℝ leading W)
    (hLower : ∀ i ∈ degrees, AnalyticOnNhd ℝ (lower i) (Prod.fst '' W))
    {U : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hU : IsOpen U)
    (hCylinder : ∀ x ∈ K, ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ U ∧
      (monomialFeatureLift powers x, t) ∈ W ∧ leading (monomialFeatureLift powers x, t) ≠ 0)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (hExpansion : ∀ x t, (x, t) ∈ U → 0 ≤ x.1 →
      test (x, t) = t ^ (d + 1) * leading (monomialFeatureLift powers x, t) +
        ∑ i ∈ degrees, t ^ i *
          ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i j) ^ (d + 1 - i) *
            lower i (monomialFeatureLift powers x))
    (normalize : ∀ {m l : ℕ}, m + l = n + k + 1 →
      ∀ (rows : (Fin a ⊕ Option ↑degrees) → Fin m → ℝ), (∀ b j, 0 ≤ rows b j) →
      ∀ (g : MixedAxes (Fin a ⊕ Option ↑degrees) (Fin l) → ℝ),
      AnalyticAt ℝ g (monomialFeatureLift rows 0) → ∀ direction r, 0 < r → r < d + 1 →
      analyticOrderAt (fun t : ℝ ↦ g (monomialFeatureLift rows (mixedOrdinaryLine direction t))) 0 =
        (r : ℕ∞) → HasPhysicalChartCover (g ∘ monomialFeatureLift rows) Set.univ) :
    ∃ (patch : Set (MixedAxes (Fin n) (Fin k) × ℝ)) (V : Set Y),
      IsClosed patch ∧ IsCompact patch ∧ patch ⊆ K ×ˢ Set.Icc (-τ) τ ∧ IsOpen V ∧ center ∈ V ∧
      (∀ x ∈ K, base x ∈ V → ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ patch) ∧
      ∃ (A : Type) (_ : Finite A) (chart : A → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          Nonempty (MixedFeatureFactor (chart j) test) ∧
          (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart j) (fun y ↦ y.1.1 i))) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k + 1 ∧
          (chart j).eval '' (chart j).domain ⊆ U ∩ {y | 0 ≤ y.1.1}) ∧
        ∀ y ∈ patch, ∃ j, y ∈ (chart j).eval '' core j := by
  -- Choose a cutoff that works uniformly over the entire compact cylinder.
  let lift (y : MixedAxes (Fin n) (Fin k) × ℝ) := (monomialFeatureLift powers y.1, y.2)
  have hLift : Continuous lift :=
    ((continuous_monomialFeatureLift hPowers).comp continuous_fst).prodMk continuous_snd
  have hLiftOn : Set.MapsTo lift (K ×ˢ Set.Icc (-τ) τ) W := fun y hy ↦
    (hCylinder _ hy.1 _ (abs_le.mpr hy.2)).2.1
  have hLowerOn : Set.MapsTo (Prod.fst ∘ lift) (K ×ˢ Set.Icc (-τ) τ) (Prod.fst '' W) :=
    fun y hy ↦ ⟨lift y, hLiftOn hy, rfl⟩
  obtain ⟨δ, hδ, hδ₁, hMargin⟩ := existsUniformStrictRatioMargin (hK.prod isCompact_Icc) degrees
    (leading ∘ lift) (fun i ↦ lower i ∘ Prod.fst ∘ lift)
    (hLeading.continuousOn.comp hLift.continuousOn hLiftOn)
    (fun y hy ↦ (hCylinder _ hy.1 _ (abs_le.mpr hy.2)).2.2)
    (fun i hi ↦ (hLower i hi).continuousOn.comp (continuous_fst.comp hLift).continuousOn hLowerOn)
  obtain ⟨J, hJ, strict, strictCore, hStrictSpec, hStrictCover⟩ :=
    existsStrictRatioChartCover degrees (fun i hi ↦ (hDegree i hi).trans (Nat.lt_succ_self _))
      powers hPowers least hLeast residual hResidual hδ₁ hτ test leading lower hW hLeading hLower hU
      hExpansion hK hCube fun x hx t ht ↦
        ⟨(hCylinder x hx t ht).1, (hCylinder x hx t ht).2.1, hMargin (x, t) ⟨hx, abs_le.mp ht⟩⟩
  have hStrict j := hStrictSpec j
  refine @existsPreparedVerticalCorePatch n k Y J _ hJ K hK (fun x hx ↦ (hCube x hx).1)
    base hBase center least hLeast δ hδ τ test U strict strictCore ?_ ?_ ?_
  · intro j
    obtain ⟨hc, hn, hg, ho, ht, hcoord, hdom⟩ := hStrict j
    refine ⟨hc, hn, ht, hcoord, ?_, hdom⟩
    rw [hg, ho]
    omega
  · exact fun x hx t hτt hp hs ↦ hStrictCover x hx t hp hτt hs
  · -- Vanishing of the attained original coefficient forces the modified height to be zero.
    intro z hz _ _ hFiber
    have hBefore := hDegree i₀ hi₀
    have hDeficit : 0 < d + 1 - i₀ := by omega
    have hScale := leastMonomialZeroOfAttainedCoefficient least (residual i₀) z.1.1 hDeficit
      hAttained (hLive _ hz) (hVan _ hz hFiber)
    have hAtZero := hCylinder z.1 hz 0 ((abs_zero : |(0 : ℝ)| = 0).symm ▸ hτ₀)
    have hLowerAt i hi := hLower i hi (monomialFeatureLift powers z.1) ⟨_, hAtZero.2.1, rfl⟩
    let exponent (i : ℕ) := least + residual i
    have hRow : exponent i₀ = least := by simp only [exponent, hAttained, add_zero]
    have hOrderRow i : least ≤ exponent i := le_add_of_nonneg_right (hResidual i)
    refine existsPreparedBoundedRatioPatch powers hPowers least hLeast exponent degrees hDegree hi₀
      hRow (fun i _ ↦ hOrderRow i) lower leading z (hCube _ hz).1 hScale hLowerAt
      (hLeading _ hAtZero.2.1) (hLive _ hz) hAtZero.2.2 hU hAtZero.1 test ?_ normalize
    intro y hy hNonneg
    have hExp := hExpansion y.1 y.2 hy hNonneg
    refine hExp.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [prodRpowAddRows hNonneg hLeast (hResidual i)]

/-- At fixed total dimension, scalar normalization
of mixed analytic pullbacks must work uniformly across all axis splittings. -/
private def HasLocalPhysicalNormalization (dim : ℕ) : Prop :=
  ∀ {n k a : ℕ}, n + k = dim →
    ∀ (powers : Fin a → Fin n → ℝ), (∀ i j, 0 ≤ powers i j) →
    ∀ (center : MixedAxes (Fin n) (Fin k)), 0 ≤ center.1 →
    ∀ (test : MixedAxes (Fin a) (Fin k) → ℝ),
    AnalyticAt ℝ test (monomialFeatureLift powers center) →
    HasPhysicalChartCoverAt (test ∘ monomialFeatureLift powers) center Set.univ

/-- After appending the physical coordinate rows, both
the original feature tuple and the physical point are analytic readouts. -/
private lemma existsCoordinateAugmentedRows {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j) :
    ∃ (rows : Fin (a + n) → Fin n → ℝ)
      (read : MixedAxes (Fin (a + n)) (Fin k) → MixedAxes (Fin a) (Fin k))
      (coordinates : MixedAxes (Fin (a + n)) (Fin k) → MixedAxes (Fin n) (Fin k)),
      (∀ i j, 0 ≤ rows i j) ∧ (∀ z, AnalyticAt ℝ read z) ∧
      (∀ z, AnalyticAt ℝ coordinates z) ∧
      (∀ x, read (monomialFeatureLift rows x) = monomialFeatureLift powers x) ∧
      ∀ x, coordinates (monomialFeatureLift rows x) = x := by
  let axis (i j : Fin n) : ℝ := if j = i then 1 else 0
  let rows := Fin.append powers axis
  let read (z : MixedAxes (Fin (a + n)) (Fin k)) : MixedAxes (Fin a) (Fin k) :=
    (fun i ↦ z.1 (i.castAdd n), z.2)
  let coordinates (z : MixedAxes (Fin (a + n)) (Fin k)) : MixedAxes (Fin n) (Fin k) :=
    (fun i ↦ z.1 (i.natAdd a), z.2)
  -- The first block keeps the original rows; the second evaluates one coordinate per row.
  refine ⟨rows, read, coordinates, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    induction i using Fin.addCases with
    | left i => simpa only [rows, Fin.append_left] using hPowers i j
    | right i =>
      simp only [rows, Fin.append_right, axis]
      split
      · exact zero_le_one
      · exact le_rfl
  · intro z
    exact (AnalyticAt.pi fun i ↦ analyticAt_mixedFeatureProjection (Fin.castAdd n i) z).prod
      analyticAt_snd
  · intro z
    exact (AnalyticAt.pi fun i ↦ analyticAt_mixedFeatureProjection (Fin.natAdd a i) z).prod
      analyticAt_snd
  · intro x
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp only [read, monomialFeatureLift, rows, Fin.append_left]
  · intro x
    refine Prod.ext (funext fun i ↦ ?_) rfl
    have hAxis (i : Fin n) : (∏ j, x.1 j ^ axis i j) = x.1 i :=
      (monomialFeatureLift_axis (fun _ ↦ 1) x i).trans (Real.rpow_one _)
    simpa only [coordinates, monomialFeatureLift, rows, Fin.append_right] using hAxis i

/-- Regular normalization at a fixed dimension and finite ordinary order. -/
private def HasRegularPhysicalNormalization (dim order : ℕ) : Prop :=
  ∀ {n k a : ℕ}, n + k = dim →
    ∀ (powers : Fin a → Fin n → ℝ), (∀ i j, 0 ≤ powers i j) →
    ∀ (test : MixedAxes (Fin a) (Fin k) → ℝ), AnalyticAt ℝ test (monomialFeatureLift powers 0) →
    ∀ direction, analyticOrderAt (fun t : ℝ ↦ test (monomialFeatureLift powers
      (mixedOrdinaryLine direction t))) 0 = (order : ℕ∞) →
    HasPhysicalChartCover (test ∘ monomialFeatureLift powers) Set.univ

/-- A compact zero slice in an open set admits a
uniform positive closed cylinder around that slice. -/
private lemma existsCompactVerticalThickness {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {U : Set (X × ℝ)} (hU : IsOpen U)
    (hZero : ∀ x ∈ K, (x, 0) ∈ U) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ K ×ˢ Set.Icc (-τ) τ ⊆ U := by
  -- Take a tube about the compact zero section, then put a closed interval inside it.
  have hSlice : K ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨base, height⟩ hPoint
    have hHeight : height = 0 := Set.mem_singleton_iff.mp hPoint.2
    rw [hHeight]
    exact hZero base hPoint.1
  obtain ⟨L, V, _, hV, hL, hVZero, hProduct⟩ :=
    generalized_tube_lemma hK isCompact_singleton hU hSlice
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hVZero rfl))
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, min_le_right _ _, fun x hx ↦ ?_⟩
  refine hProduct ⟨hL hx.1, hBall (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, sub_zero]
  exact ((abs_le.mpr hx.2).trans (min_le_left _ _)).trans_lt (half_lt_self hr)

/-- A nonzero ordinary direction splits off an analytic
vertical coordinate, with an analytic inverse. -/
private lemma existsOrdinaryPivot {k : ℕ} (direction : Fin (k + 1) → ℝ) (hd : direction ≠ 0) :
    ∃ (decode : (Fin k → ℝ) × ℝ → (Fin (k + 1) → ℝ)) (encode : (Fin (k + 1) → ℝ) → (Fin k → ℝ) × ℝ),
      (∀ z, AnalyticAt ℝ decode z) ∧ (∀ z, AnalyticAt ℝ encode z) ∧
      Function.LeftInverse encode decode ∧ Function.RightInverse encode decode ∧
      ∀ t, decode (0, t) = t • direction := by
  classical
  have hNonzero : ∃ i, direction i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨pivot, hPivot⟩ := hNonzero
  let decode (w : (Fin k → ℝ) × ℝ) (i : Fin (k + 1)) :=
    (finSuccEquiv' pivot i).elim 0 w.1 + w.2 * direction i
  let height (y : Fin (k + 1) → ℝ) := y pivot / direction pivot
  let encode (y : Fin (k + 1) → ℝ) :=
    (fun j ↦ y (pivot.succAbove j) - height y * direction (pivot.succAbove j), height y)
  have hDecode (w) : AnalyticAt ℝ decode w := by
    -- Only the complementary components receive a base increment.
    refine AnalyticAt.pi fun i ↦ ?_
    have hAdd : AnalyticAt ℝ (fun v : (Fin k → ℝ) × ℝ ↦ v.2 * direction i) w :=
      analyticAt_snd.mul analyticAt_const
    have hBase : AnalyticAt ℝ (fun v : (Fin k → ℝ) × ℝ ↦ (finSuccEquiv' pivot i).elim 0 v.1) w := by
      cases finSuccEquiv' pivot i with
      | none => exact analyticAt_const
      | some j =>
        have hFst : AnalyticAt ℝ (fun v : (Fin k → ℝ) × ℝ ↦ v.1) w := analyticAt_fst
        exact ((ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).analyticAt _).comp hFst
    exact hBase.add hAdd
  have hProj (i : Fin (k + 1)) (z : Fin (k + 1) → ℝ) : AnalyticAt ℝ (fun y ↦ y i) z :=
    ((ContinuousLinearMap.proj i : (Fin (k + 1) → ℝ) →L[ℝ] ℝ).analyticAt z)
  have hEncode (z) : AnalyticAt ℝ encode z := by
    have hHeight : AnalyticAt ℝ height z := (hProj pivot z).div_const
    exact (AnalyticAt.pi fun j ↦ (hProj (pivot.succAbove j) z).sub
      (hHeight.mul analyticAt_const)).prod hHeight
  have hHeightDecode (w) : height (decode w) = w.2 := by
    simp only [height, decode, finSuccEquiv'_at, Option.elim_none, zero_add,
      mul_div_cancel_right₀ _ hPivot]
  refine ⟨decode, encode, hDecode, hEncode, ?_, ?_, ?_⟩
  · intro w
    refine Prod.ext (funext fun j ↦ ?_) (hHeightDecode w)
    simp only [encode, hHeightDecode, decode, finSuccEquiv'_succAbove, Option.elim_some,
      add_sub_cancel_right]
  · intro y
    -- The pivot reads the line parameter and each other coordinate restores its increment.
    refine funext (Fin.succAboveCases pivot ?_ fun j ↦ ?_)
    · simp only [decode, encode, finSuccEquiv'_at, Option.elim_none, zero_add, height,
        div_mul_cancel₀ _ hPivot]
    · simp only [decode, encode, finSuccEquiv'_succAbove, Option.elim_some, sub_add_cancel]
  · intro t
    funext i
    have hBase : (finSuccEquiv' pivot i).elim (0 : ℝ) (0 : Fin k → ℝ) = 0 := by
      cases finSuccEquiv' pivot i <;> rfl
    simp only [decode, hBase, zero_add, Pi.smul_apply, smul_eq_mul]

/-- A finite positive ordinary-line order gives a
centered vertical expansion in analytic coordinates adapted to that line. -/
private lemma existsCenteredVerticalExpansionAlongDirection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k d : ℕ}
    {center : E} {test : E × (Fin (k + 1) → ℝ) → ℝ}
    (hTest : AnalyticAt ℝ test (center, 0)) (direction : Fin (k + 1) → ℝ)
    (hOrder : analyticOrderAt (fun t : ℝ ↦ test (center, t • direction)) 0 =
      ((d + 1 : ℕ) : ℕ∞)) :
    ∃ (decode : (Fin k → ℝ) × ℝ → (Fin (k + 1) → ℝ)) (encode : (Fin (k + 1) → ℝ) → (Fin k → ℝ) × ℝ)
      (shift : E × (Fin k → ℝ) → ℝ) (lower : ℕ → E × (Fin k → ℝ) → ℝ)
      (leading : (E × (Fin k → ℝ)) × ℝ → ℝ),
      (∀ z, AnalyticAt ℝ decode z) ∧ (∀ z, AnalyticAt ℝ encode z) ∧
      Function.LeftInverse encode decode ∧ Function.RightInverse encode decode ∧
      (∀ t, decode (0, t) = t • direction) ∧
      AnalyticAt ℝ shift 0 ∧ shift 0 = 0 ∧ AnalyticAt ℝ leading 0 ∧ leading 0 ≠ 0 ∧
      (∀ i < d, AnalyticAt ℝ (lower i) 0 ∧ lower i 0 = 0) ∧
      ∀ᶠ q : (E × (Fin k → ℝ)) × ℝ in 𝓝 0,
        test (center + q.1.1, decode (q.1.2, shift q.1 + q.2)) =
          q.2 ^ (d + 1) * leading q + ∑ i ∈ Finset.range d, q.2 ^ i * lower i q.1 := by
  classical
  -- A positive finite order excludes a constant line, so one coordinate can serve as pivot.
  have hDirection : direction ≠ 0 := by
    intro hZero
    subst direction
    simp only [smul_zero, analyticOrderAt_real_const] at hOrder
    split at hOrder
    · exact ENat.natCast_ne_top (d + 1) hOrder.symm
    · exact Nat.succ_ne_zero d (by exact_mod_cast hOrder.symm)
  obtain ⟨decode, encode, hDecode, hEncode, hLeft, hRight, hLine⟩ :=
    existsOrdinaryPivot direction hDirection
  -- Translate only the independent feature center, leaving the physical line unchanged.
  let read (q : (E × (Fin k → ℝ)) × ℝ) := (center + q.1.1, decode (q.1.2, q.2))
  have hRead : AnalyticAt ℝ read 0 := (analyticAt_const.add
    (analyticAt_fst.comp analyticAt_fst)).prod
    ((hDecode _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  have hReadLine (t : ℝ) : read (0, t) = (center, t • direction) := by
    simp only [read, Prod.fst_zero, Prod.snd_zero, add_zero, hLine]
  have hAtZero : read 0 = (center, 0) := by
    simpa only [Prod.mk_zero_zero, zero_smul] using hReadLine 0
  have hAnalytic := hTest.comp_of_eq hRead hAtZero
  have hSlice : analyticOrderAt (fun t : ℝ ↦ (test ∘ read) (0, t)) 0 = ((d + 1 : ℕ) : ℕ∞) :=
    (analyticOrderAt_congr (Filter.Eventually.of_forall fun t ↦ congrArg test (hReadLine t))).trans hOrder
  obtain ⟨shift, lower, leading, hShift, hShiftZero, hLeading, hUnit, hLower, hExpansion⟩ :=
    ReasLib.exists_centered_vertical_expansion hAnalytic hSlice
  exact ⟨decode, encode, shift, lower, leading, hDecode, hEncode, hLeft, hRight, hLine,
    hShift, hShiftZero, hLeading, hUnit, hLower, hExpansion⟩

/-- If the image of a compact chart core lies in an
open set `V`, the chart can be restricted so that its independent coordinate
map takes values in `V`. The core image and all specified factors are retained. -/
private lemma MixedFeatureChart.existsCoreFeatureRestriction {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain) {V : Set E} (hV : IsOpen V)
    (hImage : Set.MapsTo parent.eval K V) (tests : A → E → ℝ)
    (hFactors : ∀ i, Nonempty (MixedFeatureFactor parent (tests i))) :
    ∃ (chart : MixedFeatureChart E)
      (core : Set (MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim))),
      chart.generalizedDim = parent.generalizedDim ∧ chart.ordinaryDim = parent.ordinaryDim ∧
      IsCompact core ∧ core ⊆ chart.domain ∧ chart.eval '' core = parent.eval '' K ∧
      chart.eval '' chart.domain ⊆ parent.eval '' parent.domain ∧
      Set.MapsTo chart.coordinates chart.featureOpen V ∧
      ∀ i, Nonempty (MixedFeatureFactor chart (tests i)) := by
  -- Restrict the independent feature domain before choosing the physical enclosure.
  let W := parent.featureOpen ∩ parent.coordinates ⁻¹' V
  have hW : IsOpen W := parent.analytic_coordinates.continuousOn.isOpen_inter_preimage
    parent.isOpen_featureOpen hV
  let O := parent.openDomain ∩ monomialFeatureLift parent.powers ⁻¹' W
  have hO : IsOpen O := parent.isOpen_openDomain.inter
    (hW.preimage (continuous_monomialFeatureLift parent.powers_nonneg))
  have hKO : K ⊆ O := fun x hx ↦ ⟨(hInside hx).1,
    parent.mapsTo_featureOpen (parent.domain_subset (hInside hx)), hImage hx⟩
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  let orthant : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)) :=
    {x | 0 ≤ x.1}
  let chart : MixedFeatureChart E :=
    { parent with
      openDomain := interior L
      isOpen_openDomain := isOpen_interior
      enclosure := L ∩ orthant
      isCompact_enclosure := hL.inter_right (isClosed_Ici.preimage continuous_fst)
      enclosure_nonneg := fun _ hx ↦ hx.2
      domain_subset := fun _ hx ↦ ⟨interior_subset hx.1, hx.2⟩
      featureOpen := W
      isOpen_featureOpen := hW
      mapsTo_featureOpen := fun _ hx ↦ (hLO hx.1).2
      analytic_coordinates := parent.analytic_coordinates.mono Set.inter_subset_left }
  -- The new enclosure lies in the old domain, so the old factor units still apply.
  have hEnclosure : chart.enclosure ⊆ parent.domain := fun x hx ↦ ⟨(hLO hx.1).1, hx.2⟩
  have hDomain : chart.domain ⊆ parent.domain := fun x hx ↦ hEnclosure (chart.domain_subset hx)
  refine ⟨chart, K, rfl, rfl, hK, fun x hx ↦ ⟨hKL hx, (hInside hx).2⟩, rfl,
    Set.image_mono hDomain, fun _ hz ↦ hz.2, ?_⟩
  intro i
  obtain ⟨f⟩ := hFactors i
  exact ⟨⟨f.isZero, f.exponent, f.exponent_nonneg, f.unit,
    f.analytic_unit.mono Set.inter_subset_left, fun x hx ↦ f.unit_ne x (parent.domain_subset
      (hEnclosure hx)), fun x hx ↦ f.factor_eq x (hDomain hx)⟩⟩

/-- A neighborhood of a centered vertical expansion
can be chosen with analytic shift and coefficients and nonvanishing leading term. -/
private lemma existsVerticalExpansionValidity {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    {shift : Y → ℝ} {lower : ℕ → Y → ℝ} {leading : Y × ℝ → ℝ} {P : Y × ℝ → Prop}
    (hShift : AnalyticAt ℝ shift 0) (hLower : ∀ i < d, AnalyticAt ℝ (lower i) 0)
    (hLeading : AnalyticAt ℝ leading 0) (hUnit : leading 0 ≠ 0) (hP : ∀ᶠ z in 𝓝 0, P z) :
    ∃ V : Set (Y × ℝ), IsOpen V ∧ 0 ∈ V ∧ AnalyticOnNhd ℝ shift (Prod.fst '' V) ∧
      (∀ i < d, AnalyticOnNhd ℝ (lower i) (Prod.fst '' V)) ∧
      AnalyticOnNhd ℝ leading V ∧ (∀ z ∈ V, leading z ≠ 0) ∧ ∀ z ∈ V, P z := by
  -- Intersect the finitely many coefficient loci before shrinking the expansion neighborhood.
  let S : Set Y := {y | AnalyticAt ℝ shift y} ∩
    ⋂ i ∈ Finset.range d, {y | AnalyticAt ℝ (lower i) y}
  have hS : IsOpen S := (isOpen_analyticAt ℝ shift).inter
    (isOpen_biInter_finset fun i _ ↦ isOpen_analyticAt ℝ (lower i))
  have hS₀ : (0 : Y) ∈ S := ⟨hShift, Set.mem_iInter₂.mpr
    fun i hi ↦ hLower i (Finset.mem_range.mp hi)⟩
  have hBase₀ : (0 : Y × ℝ).1 ∈ S := hS₀
  have hBase : ∀ᶠ z : Y × ℝ in 𝓝 0, z.1 ∈ S :=
    continuous_fst.continuousAt (hS.mem_nhds hBase₀)
  have hAnalytic : ∀ᶠ z in 𝓝 0, AnalyticAt ℝ leading z :=
    (isOpen_analyticAt ℝ leading).mem_nhds hLeading
  have hNonzero : ∀ᶠ z in 𝓝 0, leading z ≠ 0 :=
    hLeading.continuousAt (eventually_ne_nhds hUnit)
  have hNear : ∀ᶠ z : Y × ℝ in 𝓝 0,
      z.1 ∈ S ∧ AnalyticAt ℝ leading z ∧ leading z ≠ 0 ∧ P z :=
    hBase.and (hAnalytic.and (hNonzero.and hP))
  obtain ⟨V, hSub, hV, hV₀⟩ := mem_nhds_iff.mp hNear
  have hAt (z : Y × ℝ) (hz : z ∈ V) :
      z.1 ∈ S ∧ AnalyticAt ℝ leading z ∧ leading z ≠ 0 ∧ P z := hSub hz
  refine ⟨V, hV, hV₀, ?_, ?_, fun z hz ↦ (hAt z hz).2.1,
    fun z hz ↦ (hAt z hz).2.2.1, fun z hz ↦ (hAt z hz).2.2.2⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hAt z hz).1.1
  · rintro i hi _ ⟨z, hz, rfl⟩
    exact Set.mem_iInter₂.mp (hAt z hz).1.2 i (Finset.mem_range.mpr hi)

/-- A vertical expansion pulls back to an open prepared
chart. The identically zero coefficients may be dropped, and the live terms
have the prescribed balancing and residual monomials, including on the axes. -/
private lemma MixedFeatureChart.existsPreparedVerticalResidual {E Y F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (parent : MixedFeatureChart E) {d : ℕ} (degrees : Finset ℕ)
    (hDegrees : degrees ⊆ Finset.range d)
    (q : E → Y) (hQ : ∀ z, AnalyticAt ℝ q z) (shift : Y → ℝ)
    (decode : E × ℝ → F) (test : F → ℝ)
    (lower : ℕ → Y → ℝ) (leading : Y × ℝ → ℝ) {V : Set (Y × ℝ)} (hV : IsOpen V)
    (hLeading : AnalyticOnNhd ℝ leading V) (hNe : ∀ z ∈ V, leading z ≠ 0)
    (hExpansion : ∀ z ∈ parent.eval '' parent.domain, ∀ t, (q z, t) ∈ V →
      test (decode (z, shift (q z) + t)) = t ^ (d + 1) * leading (q z, t) +
        ∑ i ∈ Finset.range d, t ^ i * lower i (q z))
    (compare : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) →
      MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))
    (hCompare : Continuous compare) (hPos : ∀ x, 0 ≤ x.1 → 0 ≤ (compare x).1)
    (rows : Fin parent.featureCount → Fin parent.generalizedDim → ℝ)
    (hRows : ∀ i j, 0 ≤ rows i j)
    (read : MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) →
      MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim))
    (hRead : ∀ z, AnalyticAt ℝ read z)
    (hLift : ∀ x, 0 ≤ x.1 → read (monomialFeatureLift rows x) =
      monomialFeatureLift parent.powers (compare x))
    (least : Fin parent.generalizedDim → ℝ) (residual : ℕ → Fin parent.generalizedDim → ℝ)
    (unit : ℕ → MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) → ℝ)
    (hUnit : ∀ i ∈ degrees, AnalyticOnNhd ℝ (unit i) (read ⁻¹' parent.featureOpen))
    (hCoefficients : ∀ x, 0 ≤ x.1 → compare x ∈ parent.domain →
      ∀ i ∈ Finset.range d, lower i (q (parent.eval (compare x))) =
        if i ∈ degrees then unit i (monomialFeatureLift rows x) *
          ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i j) ^ (d + 1 - i) else 0) :
    let coeff := fun z ↦ q (parent.coordinates (read z))
    let unitLead := fun z : MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) × ℝ ↦
      leading (coeff z.1, z.2)
    ∃ (W : Set (MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) × ℝ))
      (U : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) × ℝ)),
      IsOpen W ∧ IsOpen U ∧ AnalyticOnNhd ℝ unitLead W ∧
      (∀ z ∈ W, unitLead z ≠ 0) ∧
      (∀ i ∈ degrees, AnalyticOnNhd ℝ (unit i) (Prod.fst '' W)) ∧
      (∀ x t, 0 ≤ x.1 → compare x ∈ parent.domain →
        (q (parent.eval (compare x)), t) ∈ V → (x, t) ∈ U) ∧
      (∀ x t, (x, t) ∈ U → (monomialFeatureLift rows x, t) ∈ W) ∧
      (∀ x t, (x, t) ∈ U → 0 ≤ x.1 → compare x ∈ parent.domain) ∧
      ∀ x t, (x, t) ∈ U → 0 ≤ x.1 →
        test (decode (parent.eval (compare x), shift (q (parent.eval (compare x))) + t)) =
          t ^ (d + 1) * unitLead (monomialFeatureLift rows x, t) +
            ∑ i ∈ degrees, t ^ i *
              ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i j) ^ (d + 1 - i) *
                unit i (monomialFeatureLift rows x) := by
  -- Pull back the validity set first through the independent feature coordinates.
  dsimp only
  let coeff := fun z ↦ q (parent.coordinates (read z))
  let baseOpen := read ⁻¹' parent.featureOpen
  let S : Set (MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) × ℝ) :=
    Prod.fst ⁻¹' baseOpen
  let liftQ := fun z : MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) × ℝ ↦
    (coeff z.1, z.2)
  let W := S ∩ liftQ ⁻¹' V
  have hS : IsOpen S := (parent.isOpen_featureOpen.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (hRead z).continuousAt)).preimage continuous_fst
  have hLiftQ : AnalyticOnNhd ℝ liftQ S := fun z hz ↦
    (((hQ _).comp ((parent.analytic_coordinates _ hz).comp (hRead z.1))).comp
      analyticAt_fst).prod analyticAt_snd
  have hW : IsOpen W := hLiftQ.continuousOn.isOpen_inter_preimage hS hV
  let lift := fun z : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) × ℝ ↦
    (monomialFeatureLift rows z.1, z.2)
  let U := lift ⁻¹' W ∩ (compare ∘ Prod.fst) ⁻¹' parent.openDomain
  have hU : IsOpen U := (hW.preimage (((continuous_monomialFeatureLift hRows).comp
    continuous_fst).prodMk continuous_snd)).inter
    (parent.isOpen_openDomain.preimage (hCompare.comp continuous_fst))
  -- On the orthant the comparison readout agrees with the parent evaluation.
  have hReadout (x) (hx : 0 ≤ x.1) : coeff (monomialFeatureLift rows x) = q (parent.eval (compare x)) :=
    congrArg (q ∘ parent.coordinates) (hLift x hx)
  have hPair (x t) (hx : 0 ≤ x.1) : liftQ (monomialFeatureLift rows x, t) =
      (q (parent.eval (compare x)), t) := congrArg (fun y ↦ (y, t)) (hReadout x hx)
  have hDomain (x t) (hz : (x, t) ∈ U) (hx : 0 ≤ x.1) : compare x ∈ parent.domain :=
    ⟨hz.2, hPos x hx⟩
  refine ⟨W, U, hW, hU, fun z hz ↦ (hLeading _ hz.2).comp (hLiftQ z hz.1),
    fun z hz ↦ hNe _ hz.2, ?_, ?_, fun _ _ hz ↦ hz.1, hDomain, ?_⟩
  · rintro i hi _ ⟨z, hz, rfl⟩
    exact hUnit i hi _ hz.1
  · intro x t hx hDom hValid
    have hMem : read (monomialFeatureLift rows x) ∈ parent.featureOpen :=
      (hLift x hx).symm ▸ parent.mapsTo_featureOpen (parent.domain_subset hDom)
    have hLiftValid : liftQ (monomialFeatureLift rows x, t) ∈ V := (hPair x t hx).symm ▸ hValid
    exact ⟨⟨hMem, hLiftValid⟩, hDom.1⟩
  · intro x t hz hx
    have hDom := hDomain x t hz hx
    have hValid : (q (parent.eval (compare x)), t) ∈ V := (hPair x t hx) ▸ hz.1.2
    have hEq := hExpansion _ ⟨compare x, hDom, rfl⟩ t hValid
    have hLead : leading (q (parent.eval (compare x)), t) =
        leading (coeff (monomialFeatureLift rows x), t) :=
      congrArg (fun y ↦ leading (y, t)) (hReadout x hx).symm
    rw [hEq, hLead]
    congr 1
    -- Drop the zero coefficients and orient the live products as in the ratio expansion.
    rw [← Finset.sum_subset hDegrees (fun i hi hInactive ↦
      (congrArg (fun v : ℝ ↦ t ^ i * v) ((hCoefficients x hx hDom i hi).trans
        (ite_eq_right hInactive))).trans (mul_zero _))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hCoefficients x hx hDom i (hDegrees hi)).trans (ite_eq_left hi), mul_left_comm,
      mul_comm (unit i _)]

/-- On the augmented base image, the centered Taylor
coordinates and the original physical coordinates can both be read analytically. -/
private lemma existsCenteredAugmentedBaseReadout {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j) :
    ∃ (rows : Fin (a + n) → Fin n → ℝ)
      (q : MixedAxes (Fin (a + n)) (Fin k) → MixedAxes (Fin a) (Fin k))
      (physical : MixedAxes (Fin (a + n)) (Fin k) → MixedAxes (Fin n) (Fin k)),
      (∀ i j, 0 ≤ rows i j) ∧ (∀ z, AnalyticAt ℝ q z) ∧ (∀ z, AnalyticAt ℝ physical z) ∧
      (∀ x, physical (monomialFeatureLift rows x) = x) ∧
      (∀ x, q (monomialFeatureLift rows x) =
        ((monomialFeatureLift powers x).1 - (monomialFeatureLift powers (0 : MixedAxes (Fin n) (Fin k))).1,
          x.2)) ∧
      ∀ z ∈ monomialFeatureLift rows '' {x | 0 ≤ x.1}, physical z = 0 → q z = 0 := by
  obtain ⟨rows, read, physical, hRows, hRead, hPhysical, hReadLift, hPhysicalLift⟩ :=
    existsCoordinateAugmentedRows (k := k) powers hPowers
  let c := (monomialFeatureLift powers (0 : MixedAxes (Fin n) (Fin k))).1
  let q (z : MixedAxes (Fin (a + n)) (Fin k)) : MixedAxes (Fin a) (Fin k) :=
    ((read z).1 - c, (read z).2)
  -- Center only the original feature block; the ordinary base increments already start at zero.
  have hQ (z) : AnalyticAt ℝ q z :=
    ((analyticAt_fst.comp (hRead z)).sub analyticAt_const).prod (analyticAt_snd.comp (hRead z))
  have hReadout (x) : q (monomialFeatureLift rows x) = ((monomialFeatureLift powers x).1 - c, x.2) := by
    unfold q
    rw [hReadLift]
    rfl
  refine ⟨rows, q, physical, hRows, hQ, hPhysical, hPhysicalLift, hReadout, ?_⟩
  rintro _ ⟨x, _, rfl⟩ hx
  rw [hPhysicalLift] at hx
  rw [hx, hReadout, sub_self]
  rfl

/-- A finite family of analytic base tests admits a
factorized cover whose independent coordinate maps stay in a given open
neighborhood of the feature center. -/
private lemma existsRestrictedFactorizedFeatureBaseCover {n k a : ℕ} {A : Type*} [Fintype A]
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (center : MixedAxes (Fin n) (Fin k))
    (normalize : ∀ {n' k' a' : ℕ}, n' + k' ≤ n + k →
      ∀ (rows : Fin a' → Fin n' → ℝ), (∀ i j, 0 ≤ rows i j) →
      ∀ (y : MixedAxes (Fin n') (Fin k')), 0 ≤ y.1 →
      ∀ (g : MixedAxes (Fin a') (Fin k') → ℝ), AnalyticAt ℝ g (monomialFeatureLift rows y) →
        HasPhysicalChartCoverAt (g ∘ monomialFeatureLift rows) y Set.univ)
    (tests : A → MixedAxes (Fin a) (Fin k) → ℝ)
    (hTests : ∀ i, AnalyticAt ℝ (tests i) (monomialFeatureLift powers center))
    {U : Set (MixedAxes (Fin a) (Fin k))} (hU : IsOpen U)
    (hCenter : monomialFeatureLift powers center ∈ U) :
    ∃ V : Set (MixedAxes (Fin n) (Fin k)), IsOpen V ∧ center ∈ V ∧
      ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin a) (Fin k)))
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
        (∀ i, Nonempty (MixedFeatureFactor (chart j) (tests i))) ∧
        (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k ∧
        (chart j).eval '' (chart j).domain ⊆ monomialFeatureLift powers '' {x | 0 ≤ x.1} ∧
        Set.MapsTo (chart j).coordinates (chart j).featureOpen U) ∧
      ∀ x ∈ V, 0 ≤ x.1 → ∃ j, monomialFeatureLift powers x ∈ (chart j).eval '' core j := by
  classical
  -- Use the finite image of the tests to obtain the factorized compact cores.
  let S := Finset.univ.image tests
  have hS (g) (hg : g ∈ S) : AnalyticAt ℝ g (monomialFeatureLift powers center) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact hTests i
  obtain ⟨V, hV, hVCenter, count, parent, K, hSpec, hCover⟩ :=
    existsFactorizedFeatureBaseCover powers hPowers center normalize S hS (hU.mem_nhds hCenter)
  -- Restrict on each core independently; chart counts and core images do not change.
  have hRestricted (j : Fin count) := by
    obtain ⟨hK, hInside, hFactor, _, hImage⟩ := hSpec j
    exact (parent j).existsCoreFeatureRestriction hK hInside hU
      (fun x hx ↦ (hImage ⟨x, hInside hx, rfl⟩).1) tests
      (fun i ↦ hFactor (tests i) (Finset.mem_image_of_mem tests (Finset.mem_univ i)))
  choose chart core hGen hOrd hCore hInside hImage hDomain hFeature hFactor using hRestricted
  refine ⟨V, hV, hVCenter, count, chart, core, ?_, ?_⟩
  · intro j
    obtain ⟨_, _, _, hDim, hDom⟩ := hSpec j
    refine ⟨hCore j, hInside j, hFactor j, ?_, (hDomain j).trans
      (hDom.trans Set.inter_subset_right), hFeature j⟩
    rwa [hGen j, hOrd j]
  · intro x hx hPos
    obtain ⟨j, hj⟩ := hCover x hx hPos
    exact ⟨j, (hImage j).symm ▸ hj⟩

/-- The chart parameters over a compact zero slice share
a common closed vertical interval on which the leading term stays valid. -/
private lemma existsPreparedVerticalCylinder {n k a : ℕ}
    {K : Set (MixedAxes (Fin n) (Fin k))} (hK : IsCompact K)
    (rows : Fin a → Fin n → ℝ)
    {U : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hU : IsOpen U)
    {W : Set (MixedAxes (Fin a) (Fin k) × ℝ)}
    (leading : MixedAxes (Fin a) (Fin k) × ℝ → ℝ) (hUnit : ∀ z ∈ W, leading z ≠ 0)
    (hZero : ∀ x ∈ K, (x, 0) ∈ U)
    (hValid : ∀ x t, (x, t) ∈ U → (monomialFeatureLift rows x, t) ∈ W) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ K ×ˢ Set.Icc (-τ) τ ⊆ U ∧
      ∀ x ∈ K, ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ U ∧
        (monomialFeatureLift rows x, t) ∈ W ∧ leading (monomialFeatureLift rows x, t) ≠ 0 := by
  -- Compactness gives one height bound; validity then follows on the entire cylinder.
  obtain ⟨τ, hPos, hLe, hTube⟩ := existsCompactVerticalThickness hK hU hZero
  refine ⟨τ, hPos, hLe, hTube, ?_⟩
  intro x hx t ht
  have hIn : (x, t) ∈ U := hTube ⟨hx, abs_le.mp ht⟩
  have hFeature := hValid x t hIn
  exact ⟨hIn, hFeature, hUnit _ hFeature⟩

/-- A weighted comparison for the live Taylor coefficients
gives coefficient equations indexed by the original degrees. In particular,
the attained weighted term vanishes wherever its coefficient vanishes. -/
private lemma MixedFeatureChart.existsLiveTaylorCoefficientCores {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Zero Y] (parent : MixedFeatureChart E)
    {d : ℕ} (q : E → Y) (lower : ℕ → Y → ℝ) (hZero : ∀ i < d, lower i 0 = 0)
    (factor : ∀ i : Fin d, MixedFeatureFactor parent (lower i ∘ q))
    (hLive : ∃ i, (factor i).isZero = false)
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain) :
    ∃ (degrees : Finset ℕ), degrees ⊆ Finset.range d ∧
      ∃ (B : Type) (_ : Finite B) (scale : ℝ)
        (substitution : B → Fin parent.generalizedDim → Fin parent.generalizedDim → ℝ),
      0 < scale ∧ (∀ b i j, 0 ≤ substitution b i j) ∧
      let compare := fun b (x : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)) ↦
        (fun i ↦ scale * (monomialFeatureLift (substitution b) x).1 i, x.2)
      ∃ (core : B → Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)))
        (least : B → Fin parent.generalizedDim → ℝ)
        (residual : B → ℕ → Fin parent.generalizedDim → ℝ) (index : B → ℕ)
        (rows : B → Fin parent.featureCount → Fin parent.generalizedDim → ℝ)
        (read : B → MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) →
          MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim))
        (unit : B → ℕ → MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) → ℝ),
        (∀ b i j, 0 ≤ rows b i j) ∧ (∀ b z, AnalyticAt ℝ (read b) z) ∧
        (∀ b, 0 ≤ least b) ∧ (∀ b i, 0 ≤ residual b i) ∧
        (∀ b, index b ∈ degrees ∧ residual b (index b) = 0) ∧
        (∀ b, IsCompact (core b)) ∧
        (∀ b x, x ∈ core b → x.1 ∈ Set.Icc 0 1 ∧ compare b x ∈ K) ∧
        (∀ b i, i ∈ degrees → AnalyticOnNhd ℝ (unit b i) (read b ⁻¹' parent.featureOpen)) ∧
        (∀ b x, x ∈ core b → unit b (index b) (monomialFeatureLift (rows b) x) ≠ 0) ∧
        (∀ b x, 0 ≤ x.1 → read b (monomialFeatureLift (rows b) x) =
          monomialFeatureLift parent.powers (compare b x)) ∧
        (∀ b x, 0 ≤ x.1 → compare b x ∈ parent.domain → ∀ i ∈ Finset.range d,
          lower i (q (parent.eval (compare b x))) =
            if i ∈ degrees then unit b i (monomialFeatureLift (rows b) x) *
              ((∏ j, x.1 j ^ least b j) * ∏ j, x.1 j ^ residual b i j) ^ (d + 1 - i) else 0) ∧
        (∀ b x, x ∈ core b → q (parent.eval (compare b x)) = 0 →
          unit b (index b) (monomialFeatureLift (rows b) x) *
            ((∏ j, x.1 j ^ least b j) * ∏ j, x.1 j ^ residual b (index b) j) ^
              (d + 1 - index b) = 0) ∧
        K = ⋃ b, compare b '' core b := by
  classical
  -- Compare only the factors that are not identically zero.
  let degrees := (Finset.range d).filter fun i ↦ ∃ hi : i < d, (factor ⟨i, hi⟩).isZero = false
  have hSub : degrees ⊆ Finset.range d := Finset.filter_subset _ _
  let degree (i : ↑degrees) : Fin d := ⟨i, Finset.mem_range.mp (hSub i.property)⟩
  have hFlag (i : ↑degrees) : (factor (degree i)).isZero = false := by
    obtain ⟨hi, h⟩ := (Finset.mem_filter.mp i.property).2
    exact h
  have hNonempty : Nonempty (↑degrees) := by
    obtain ⟨i, hi⟩ := hLive
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, i.isLt, hi⟩⟩⟩
  let weight (i : ↑degrees) := d + 1 - i.val
  have hWeight (i : ↑degrees) : 0 < weight i := Nat.sub_pos_of_lt (Nat.lt_succ_of_lt (degree i).isLt)
  obtain ⟨B, hB, eval, core, least, row, index, rows, read, u, hRows, hRead, hLeast, hRow,
    hIndex, hCore, hCube, hUnit, hNe, hLift, hEq, hCover, scale, substitution,
    hScale, hSubstitution, hEval⟩ :=
    @MixedFeatureChart.existsPreparedWeightedCoefficientCores E _ _ parent (↑degrees) _
      hNonempty (fun i ↦ lower i ∘ q) (fun i ↦ factor (degree i)) hFlag weight hWeight K hK hInside
  -- Extend rows and units by zero; this gives a common sum over the original degrees.
  let residual (b) (i : ℕ) := if hi : i ∈ degrees then row b ⟨i, hi⟩ else 0
  let unit (b) (i : ℕ) := if hi : i ∈ degrees then u b ⟨i, hi⟩ else 0
  have hResidual (b) (i : ↑degrees) : residual b i = row b i := dite_eq_left i.property
  have hUnitAt (b) (i : ↑degrees) : unit b i = u b i := dite_eq_left i.property
  have hCoefficient (b x) (hx : 0 ≤ x.1) (hDom : eval b x ∈ parent.domain)
      (i : ℕ) (hi : i ∈ Finset.range d) :
      lower i (q (parent.eval (eval b x))) =
        if i ∈ degrees then unit b i (monomialFeatureLift (rows b) x) *
          ((∏ j, x.1 j ^ least b j) * ∏ j, x.1 j ^ residual b i j) ^ (d + 1 - i) else 0 := by
    by_cases hIn : i ∈ degrees
    · let j : ↑degrees := ⟨i, hIn⟩
      rw [ite_eq_left hIn, hResidual b j, hUnitAt b j]
      exact hEq b j x hx hDom
    · have hFalse : (factor ⟨i, Finset.mem_range.mp hi⟩).isZero ≠ false :=
        fun h ↦ hIn (Finset.mem_filter.mpr ⟨hi, Finset.mem_range.mp hi, h⟩)
      have hZeroFlag := Bool.eq_true_of_not_eq_false hFalse
      simpa only [hZeroFlag, ite_true, Function.comp_apply, MixedFeatureChart.eval,
        ite_eq_right hIn] using
        (factor ⟨i, Finset.mem_range.mp hi⟩).factor_eq _ hDom
  have hVan (b x) (hx : x ∈ core b) (hq : q (parent.eval (eval b x)) = 0) :
      unit b (index b) (monomialFeatureLift (rows b) x) *
        ((∏ j, x.1 j ^ least b j) * ∏ j, x.1 j ^ residual b (index b) j) ^
          (d + 1 - (index b).val) = 0 := by
    have hAt := hCoefficient b x (hCube b x hx).1.1 (hInside (hCube b x hx).2) _
      (hSub (index b).property)
    rw [hq, hZero _ (degree (index b)).isLt, ite_eq_left (index b).property] at hAt
    exact hAt.symm
  have hCompare : eval = fun b x ↦
      (fun i ↦ scale * (monomialFeatureLift (substitution b) x).1 i, x.2) := funext fun b ↦ funext (hEval b)
  refine ⟨degrees, hSub, B, hB, scale, substitution, hScale, hSubstitution, ?_⟩
  rw [← hCompare]
  refine ⟨core, least, residual, fun b ↦ index b, rows, read, unit, hRows, hRead, hLeast,
    ?_, fun b ↦ ⟨(index b).property, (hResidual b (index b)).trans (hIndex b)⟩,
    hCore, hCube, ?_, ?_, hLift, hCoefficient, hVan, hCover⟩
  · intro b i
    by_cases hi : i ∈ degrees
    · rw [hResidual b ⟨i, hi⟩]
      exact hRow b ⟨i, hi⟩
    · have hOff : residual b i = 0 := dite_eq_right hi
      rw [hOff]
  · intro b i hi
    rw [hUnitAt b ⟨i, hi⟩]
    exact hUnit b ⟨i, hi⟩
  · intro b x hx
    rw [hUnitAt b (index b)]
    exact hNe b (index b) x hx

/-- A centered Taylor expansion has a compact base
cover factoring its lower coefficients and its original generalized coordinates.
On the independent features of each base chart, the shift is analytic and the
zero-height slice lies in the domain of the expansion. -/
private lemma existsCenteredFactorizedVerticalBaseCover {n k a d : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (normalize : ∀ {n' k' a' : ℕ}, n' + k' ≤ n + k →
      ∀ (rows : Fin a' → Fin n' → ℝ), (∀ i j, 0 ≤ rows i j) →
      ∀ (y : MixedAxes (Fin n') (Fin k')), 0 ≤ y.1 →
      ∀ (g : MixedAxes (Fin a') (Fin k') → ℝ), AnalyticAt ℝ g (monomialFeatureLift rows y) →
        HasPhysicalChartCoverAt (g ∘ monomialFeatureLift rows) y Set.univ)
    (shift : MixedAxes (Fin a) (Fin k) → ℝ) (lower : ℕ → MixedAxes (Fin a) (Fin k) → ℝ)
    {V : Set (MixedAxes (Fin a) (Fin k) × ℝ)} (hV : IsOpen V) (hV₀ : 0 ∈ V)
    (hShift : AnalyticOnNhd ℝ shift (Prod.fst '' V)) (hLower : ∀ i < d, AnalyticAt ℝ (lower i) 0) :
    ∃ (rows : Fin (a + n) → Fin n → ℝ)
      (q : MixedAxes (Fin (a + n)) (Fin k) → MixedAxes (Fin a) (Fin k))
      (physical : MixedAxes (Fin (a + n)) (Fin k) → MixedAxes (Fin n) (Fin k)),
      (∀ z, AnalyticAt ℝ q z) ∧ (∀ z, AnalyticAt ℝ physical z) ∧
      (∀ x, physical (monomialFeatureLift rows x) = x) ∧
      (∀ x, q (monomialFeatureLift rows x) =
        ((monomialFeatureLift powers x).1 - (monomialFeatureLift powers (0 : MixedAxes (Fin n) (Fin k))).1,
          x.2)) ∧
      (∀ z ∈ monomialFeatureLift rows '' {x | 0 ≤ x.1}, physical z = 0 → q z = 0) ∧
      ∃ O : Set (MixedAxes (Fin n) (Fin k)), IsOpen O ∧ 0 ∈ O ∧
        ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin (a + n)) (Fin k)))
          (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          (∀ i : Fin d, Nonempty (MixedFeatureFactor (chart j) (lower i ∘ q))) ∧
          (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart j) (fun z ↦ (physical z).1 i))) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k ∧
          (chart j).eval '' (chart j).domain ⊆ monomialFeatureLift rows '' {x | 0 ≤ x.1} ∧
          (∀ z ∈ (chart j).featureOpen, (q ((chart j).coordinates z), 0) ∈ V) ∧
          AnalyticOnNhd ℝ (shift ∘ q ∘ (chart j).coordinates) (chart j).featureOpen) ∧
        ∀ x ∈ O, 0 ≤ x.1 → ∃ j, monomialFeatureLift rows x ∈ (chart j).eval '' core j := by
  obtain ⟨rows, q, physical, hRows, hQ, hPhysical, hRead, hCentered, hFiber⟩ :=
    existsCenteredAugmentedBaseReadout (k := k) powers hPowers
  -- Use the preimage of the zero-height slice as the feature validity region.
  let slice := fun z : MixedAxes (Fin (a + n)) (Fin k) ↦ (q z, (0 : ℝ))
  let valid := slice ⁻¹' V
  have hSlice : Continuous slice :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hQ z).continuousAt).prodMk continuous_const
  have hOriginPos : (0 : MixedAxes (Fin n) (Fin k)) ∈ {x | 0 ≤ x.1} :=
    fun _ ↦ le_rfl
  have hQ₀ : q (monomialFeatureLift rows 0) = 0 :=
    hFiber _ ⟨0, hOriginPos, rfl⟩ (hRead 0)
  have hValid₀ : monomialFeatureLift rows 0 ∈ valid := by
    refine Set.mem_preimage.mpr ?_
    simpa only [slice, hQ₀, Prod.mk_zero_zero] using hV₀
  -- Factor both the Taylor coefficients and the generalized coordinate tests.
  let tests : Fin d ⊕ Fin n → MixedAxes (Fin (a + n)) (Fin k) → ℝ :=
    Sum.elim (fun i ↦ lower i ∘ q) (fun i z ↦ (physical z).1 i)
  have hTests (i : Fin d ⊕ Fin n) : AnalyticAt ℝ (tests i) (monomialFeatureLift rows 0) := by
    cases i with
    | inl i => exact (hLower i i.isLt).comp_of_eq (hQ _) hQ₀
    | inr i => exact (analyticAt_mixedFeatureProjection i _).comp (hPhysical _)
  obtain ⟨O, hO, hO₀, count, chart, core, hSpec, hCover⟩ :=
    existsRestrictedFactorizedFeatureBaseCover rows hRows 0 normalize tests hTests
      (hV.preimage hSlice) hValid₀
  refine ⟨rows, q, physical, hQ, hPhysical, hRead, hCentered, hFiber, O, hO, hO₀,
    count, chart, core, ?_, hCover⟩
  intro j
  obtain ⟨hK, hInside, hFactor, hDim, hDomain, hValid⟩ := hSpec j
  refine ⟨hK, hInside, fun i ↦ hFactor (.inl i), fun i ↦ hFactor (.inr i), hDim, hDomain,
    fun z hz ↦ hValid hz, ?_⟩
  intro z hz
  have hInput : q ((chart j).coordinates z) ∈ Prod.fst '' V :=
    ⟨slice ((chart j).coordinates z), hValid hz, rfl⟩
  have hRead : AnalyticAt ℝ (q ∘ (chart j).coordinates) z :=
    (hQ _).comp ((chart j).analytic_coordinates z hz)
  have hShiftAt : AnalyticAt ℝ (shift ∘ (q ∘ (chart j).coordinates)) z :=
    (hShift _ hInput).comp (f := q ∘ (chart j).coordinates) (x := z) hRead
  simpa only [Function.comp_assoc] using hShiftAt

/-- A chart cover of the residual on a closed vertical
patch composes with the shifted decoder, preserving the child dimensions and
the inherited base factors. -/
private lemma MixedFeatureChart.existsShiftedVerticalImageCoreCover {E F J I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (base : MixedFeatureChart E)
    (sub : Fin base.generalizedDim → Fin base.generalizedDim → ℝ) (hSub : ∀ i j, 0 ≤ sub i j)
    {scale : ℝ} (hScale : 0 < scale) (shift : E → ℝ)
    (hShift : AnalyticOnNhd ℝ (shift ∘ base.coordinates) base.featureOpen)
    (decode : E × ℝ → F) (hDecode : ∀ z, AnalyticAt ℝ decode z)
    (test : F → ℝ) (baseTests : I → E → ℝ) (tests : I → F → ℝ)
    (hTests : ∀ i z, tests i (decode z) = baseTests i z.1)
    (hInherit : ∀ i, Nonempty (MixedFeatureFactor base (baseTests i)))
    {K : Set (MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim))} (hK : IsCompact K)
    (hKPos : ∀ x ∈ K, 0 ≤ x.1)
    (hBase : ∀ x ∈ K, (fun i ↦ scale * (monomialFeatureLift sub x).1 i, x.2) ∈ base.domain)
    {τ : ℝ} {U patch : Set (MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim) × ℝ)}
    (hU : IsOpen U) (hKU : K ×ˢ Set.Icc (-τ) τ ⊆ U)
    (hPatch : IsClosed patch) (hPatchK : patch ⊆ K ×ˢ Set.Icc (-τ) τ)
    (child : J → MixedFeatureChart (MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim) × ℝ))
    (core : ∀ j, Set (MixedAxes (Fin (child j).generalizedDim) (Fin (child j).ordinaryDim))) :
    let compare := fun x : MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim) ↦
      (fun i ↦ scale * (monomialFeatureLift sub x).1 i, x.2)
    let image := fun z : MixedAxes (Fin base.generalizedDim) (Fin base.ordinaryDim) × ℝ ↦
      decode (base.eval (compare z.1), shift (base.eval (compare z.1)) + z.2)
    (∀ j, IsCompact (core j) ∧ core j ⊆ (child j).domain) →
    (∀ z ∈ patch, ∃ j, z ∈ (child j).eval '' core j) →
    (∀ j, Nonempty (MixedFeatureFactor (child j) (test ∘ image)) ∧
      ∀ i : Fin base.generalizedDim, Nonempty (MixedFeatureFactor (child j) (fun z ↦ z.1.1 i))) →
    (∀ j, (child j).eval '' (child j).domain ⊆ {z | 0 ≤ z.1.1}) →
    ∃ (chart : J → MixedFeatureChart F)
      (post : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
      (∀ j, IsCompact (post j) ∧ post j ⊆ (chart j).domain ∧
        (chart j).generalizedDim = (child j).generalizedDim ∧
        (chart j).ordinaryDim = (child j).ordinaryDim ∧
        Nonempty (MixedFeatureFactor (chart j) test) ∧
        (∀ i, Nonempty (MixedFeatureFactor (chart j) (tests i))) ∧
        (chart j).eval '' (chart j).domain ⊆ image '' (U ∩ {z | 0 ≤ z.1.1})) ∧
      ∀ z ∈ patch, ∃ j, image z ∈ (chart j).eval '' post j := by
  intro compare image hCore hCover hFactors hOrthant
  -- Build the parent on the full cylinder, so its split domain contains the patch.
  obtain ⟨parent, keep, slot, hCylinder, hMaps, hEval, hFactor⟩ :=
    base.existsShiftedVerticalParent sub hSub hScale (shift ∘ base.coordinates) hShift
      decode hDecode hK hKPos hBase hU hKU
  let split := splitVerticalAxes keep slot
  have hImage (y) (hy : y ∈ parent.domain) : parent.eval y = image (split y) := hEval y hy
  have hTest (y) (hy : y ∈ parent.domain) : test (parent.eval y) = (test ∘ image) (split y) :=
    congrArg test (hImage y hy)
  have hInherited (g) (hg : g ∈ Set.range tests) : Nonempty (MixedFeatureFactor parent g) := by
    obtain ⟨i, rfl⟩ := hg
    exact hFactor _ _ (hTests i) (hInherit i)
  obtain ⟨chart, post, hSpec, hPost⟩ := parent.existsVerticalImageCoreCover keep slot test
    (test ∘ image) hTest hPatch (hPatchK.trans hCylinder) child core hCore hCover hFactors
    hOrthant hInherited
  -- Read the composed domains and core images through the same split-coordinate equation.
  refine ⟨chart, post, ?_, ?_⟩
  · intro j
    obtain ⟨hCompact, hInside, hGen, hOrd, hScalar, hTests', hDomain⟩ := hSpec j
    refine ⟨hCompact, hInside, hGen, hOrd, hScalar, fun i ↦ hTests' _ ⟨i, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hDomain hz
    exact ⟨split y, hMaps hy, (hImage y hy).symm⟩
  · intro z hz
    obtain ⟨y, hy, he⟩ := hCylinder (hPatchK hz)
    have hJoin : y = joinVerticalAxes keep slot z :=
      (joinVerticalAxes_split keep slot y).symm.trans (congrArg _ he)
    have hValue : parent.eval (joinVerticalAxes keep slot z) = image z :=
      (congrArg parent.eval hJoin.symm).trans ((hImage y hy).trans (congrArg image he))
    rw [← hValue]
    exact hPost z hz

/-- A centered slice of smaller dimension or smaller
ordinary order can be covered using the corresponding induction hypothesis. -/
private lemma existsPhysicalCoverOfSmallerDimensionOrOrder {n k dim r degree : ℕ} {B : Type}
    [Fintype B] (hDim : n + k ≤ dim) (hr : r < degree)
    (hSmaller : ∀ m < dim, HasLocalPhysicalNormalization m)
    (hOrder : ∀ s < degree, HasRegularPhysicalNormalization dim s)
    (powers : B → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (test : MixedAxes B (Fin k) → ℝ) (hTest : AnalyticAt ℝ test (monomialFeatureLift powers 0))
    (direction : Fin k → ℝ)
    (hSlice : analyticOrderAt (fun t : ℝ ↦ test (monomialFeatureLift powers
      (mixedOrdinaryLine direction t))) 0 = (r : ℕ∞)) :
    HasPhysicalChartCover (test ∘ monomialFeatureLift powers) Set.univ := by
  -- Number only the independent features. The physical space and the line are unchanged.
  let e := Fintype.equivFin B
  let rows (i : Fin (Fintype.card B)) := powers (e.symm i)
  let read (y : MixedAxes (Fin (Fintype.card B)) (Fin k)) : MixedAxes B (Fin k) :=
    (y.1 ∘ e, y.2)
  have hRead (y) : AnalyticAt ℝ read y :=
    (AnalyticAt.pi fun b ↦ analyticAt_mixedFeatureProjection (e b) y).prod analyticAt_snd
  have hLift (y : MixedAxes (Fin n) (Fin k)) : read (monomialFeatureLift rows y) =
      monomialFeatureLift powers y := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp only [read, rows, monomialFeatureLift, Function.comp_apply, Equiv.symm_apply_apply]
  let numbered := test ∘ read
  have hNumbered : AnalyticAt ℝ numbered (monomialFeatureLift rows 0) :=
    hTest.comp_of_eq (hRead _) (hLift 0)
  have hPullback : numbered ∘ monomialFeatureLift rows = test ∘ monomialFeatureLift powers :=
    funext fun y ↦ congrArg test (hLift y)
  rw [← hPullback]
  -- When the dimension does not drop, the slice order supplies the strict decrease.
  rcases lt_or_eq_of_le hDim with hLt | hEq
  · exact hSmaller _ hLt rfl rows (fun i j ↦ hPowers (e.symm i) j) 0 le_rfl numbered hNumbered
  · have hLine : (fun t : ℝ ↦ numbered (monomialFeatureLift rows (mixedOrdinaryLine direction t))) =
        fun t : ℝ ↦ test (monomialFeatureLift powers (mixedOrdinaryLine direction t)) :=
      funext fun t ↦ congrFun hPullback (mixedOrdinaryLine direction t)
    exact hOrder r hr hEq rows (fun i j ↦ hPowers (e.symm i) j) numbered hNumbered direction
      (hLine.symm ▸ hSlice)

/-- A prepared comparison core with an attained live
coefficient has a shifted physical chart cover near the center fiber. -/
private lemma MixedFeatureChart.existsLiveShiftedVerticalCoreCover {E Y F I : Type*} {X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MetricSpace X]
    (parent : MixedFeatureChart E) {dim d attained : ℕ}
    (hDim : parent.generalizedDim + parent.ordinaryDim + 1 ≤ dim)
    (hSmaller : ∀ m < dim, HasLocalPhysicalNormalization m)
    (hOrder : ∀ r < d + 1, HasRegularPhysicalNormalization dim r)
    (physical : E → X) (hPhysical : Continuous physical) (center : X)
    (q : E → Y) (hQ : ∀ z, AnalyticAt ℝ q z) (shift : Y → ℝ)
    (hShift : AnalyticOnNhd ℝ (shift ∘ q ∘ parent.coordinates) parent.featureOpen)
    (decode : E × ℝ → F) (hDecode : ∀ z, AnalyticAt ℝ decode z)
    (test : F → ℝ) (baseTests : I → E → ℝ) (tests : I → F → ℝ)
    (hTests : ∀ i z, tests i (decode z) = baseTests i z.1)
    (hInherit : ∀ i, Nonempty (MixedFeatureFactor parent (baseTests i)))
    (lower : ℕ → Y → ℝ) (leading : Y × ℝ → ℝ) {V : Set (Y × ℝ)} (hV : IsOpen V)
    (hLeading : AnalyticOnNhd ℝ leading V) (hNe : ∀ z ∈ V, leading z ≠ 0)
    (hZeroSlice : ∀ z ∈ parent.featureOpen, (q (parent.coordinates z), 0) ∈ V)
    (hExpansion : ∀ z ∈ parent.eval '' parent.domain, ∀ t, (q z, t) ∈ V →
      test (decode (z, shift (q z) + t)) = t ^ (d + 1) * leading (q z, t) +
        ∑ i ∈ Finset.range d, t ^ i * lower i (q z))
    (sub : Fin parent.generalizedDim → Fin parent.generalizedDim → ℝ) (hSub : ∀ i j, 0 ≤ sub i j)
    {scale : ℝ} (hScale : 0 < scale)
    (rows : Fin parent.featureCount → Fin parent.generalizedDim → ℝ)
    (hRows : ∀ i j, 0 ≤ rows i j)
    (read : MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) →
      MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim))
    (hRead : ∀ z, AnalyticAt ℝ read z)
    (least : Fin parent.generalizedDim → ℝ) (hLeast : 0 ≤ least)
    (residual : ℕ → Fin parent.generalizedDim → ℝ) (hResidual : ∀ i, 0 ≤ residual i)
    (hAttained : residual attained = 0) (degrees : Finset ℕ)
    (hDegrees : degrees ⊆ Finset.range d) (hAttainedMem : attained ∈ degrees)
    (unit : ℕ → MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) → ℝ)
    (hUnit : ∀ i ∈ degrees, AnalyticOnNhd ℝ (unit i) (read ⁻¹' parent.featureOpen))
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hCube : ∀ x ∈ K, x.1 ∈ Set.Icc 0 1)
    (hLive : ∀ x ∈ K, unit attained (monomialFeatureLift rows x) ≠ 0) :
    let compare := fun x : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) ↦
      (fun i ↦ scale * (monomialFeatureLift sub x).1 i, x.2)
    let value := parent.eval ∘ compare
    (∀ x ∈ K, compare x ∈ parent.domain) →
    (∀ x, 0 ≤ x.1 → read (monomialFeatureLift rows x) =
      monomialFeatureLift parent.powers (compare x)) →
    (∀ x, 0 ≤ x.1 → compare x ∈ parent.domain → ∀ i ∈ Finset.range d, lower i (q (value x)) =
      if i ∈ degrees then unit i (monomialFeatureLift rows x) *
        ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual i j) ^ (d + 1 - i) else 0) →
    (∀ x ∈ K, physical (value x) = center → unit attained (monomialFeatureLift rows x) *
      ((∏ j, x.1 j ^ least j) * ∏ j, x.1 j ^ residual attained j) ^ (d + 1 - attained) = 0) →
    ∃ (τ : ℝ) (N : Set X) (D : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) × ℝ)),
      0 < τ ∧ IsOpen N ∧ center ∈ N ∧ IsOpen D ∧
      (∀ x t, (x, t) ∈ D → 0 ≤ x.1 → compare x ∈ parent.domain) ∧
      ∃ (A : Type) (_ : Finite A) (chart : A → MixedFeatureChart F)
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          Nonempty (MixedFeatureFactor (chart j) test) ∧
          (∀ i, Nonempty (MixedFeatureFactor (chart j) (tests i))) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ dim ∧
          (chart j).eval '' (chart j).domain ⊆
            (fun z ↦ decode (value z.1, shift (q (value z.1)) + z.2)) '' (D ∩ {z | 0 ≤ z.1.1})) ∧
        ∀ x ∈ K, physical (value x) ∈ N → ∀ t : ℝ, |t| ≤ τ →
          ∃ j, decode (value x, shift (q (value x)) + t) ∈ (chart j).eval '' core j := by
  intro compare value hBase hLift hCoefficients hVan
  -- The compact comparison core inherits its valid zero section from the base chart.
  have hCompare : Continuous compare :=
    (continuous_pi fun i ↦ continuous_const.mul
      ((continuous_apply i).comp (continuous_fst.comp (continuous_monomialFeatureLift hSub)))).prodMk
      continuous_snd
  have hPos (x) (hx : 0 ≤ x.1) : 0 ≤ (compare x).1 := fun i ↦
    mul_nonneg hScale.le (Finset.prod_nonneg (s := Finset.univ) fun j _ ↦
      Real.rpow_nonneg (hx j) (sub i j))
  obtain ⟨W, U, hW, hU, hLead, hLeadNe, hCoeffUnit, hInU, hInW, hDomain, hPrepared⟩ :=
    parent.existsPreparedVerticalResidual degrees hDegrees q hQ shift decode test lower leading
      hV hLeading hNe hExpansion compare hCompare hPos rows hRows read hRead hLift least residual
      unit hUnit hCoefficients
  have hBaseFeature : Set.MapsTo compare K (monomialFeatureLift parent.powers ⁻¹' parent.featureOpen) :=
    fun x hx ↦ parent.mapsTo_featureOpen (parent.domain_subset (hBase x hx))
  have hZero (x) (hx : x ∈ K) : (x, 0) ∈ U :=
    hInU x 0 (hCube x hx).1 (hBase x hx) (hZeroSlice _ (hBaseFeature hx))
  obtain ⟨τ, hτ, hτ₁, hTube, hCylinder⟩ := existsPreparedVerticalCylinder hK rows hU _ hLeadNe hZero hInW
  let image : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) × ℝ → F :=
    fun z ↦ decode (value z.1, shift (q (value z.1)) + z.2)
  have hBaseContinuous : ContinuousOn (physical ∘ value) K :=
    hPhysical.comp_continuousOn (parent.continuousOn_eval.comp hCompare.continuousOn hBaseFeature)
  -- Use the strict order drop only when the corresponding dimension does not drop.
  obtain ⟨patch, N, hClosed, _, hPatch, hN, hCenter, hPatchCover, A, hA, child, childCore,
    hChild, hCover⟩ := existsPreparedLiveVerticalCorePatch (base := physical ∘ value)
      hK hCube hBaseContinuous center rows hRows
      least hLeast residual hResidual hAttained degrees (fun _ hi ↦ Finset.mem_range.mp (hDegrees hi))
      hAttainedMem unit _ hLive hVan hτ.le hτ₁ hW hLead hCoeffUnit hU hCylinder (test ∘ image)
      hPrepared (fun hSize rows' hRows' g hg w r _ hr hSlice ↦
        existsPhysicalCoverOfSmallerDimensionOrOrder (hSize.trans_le hDim) hr hSmaller hOrder
          rows' hRows' g hg w hSlice)
  -- Apply the shifted parent on this same cylinder and keep the child's dimension bound.
  obtain ⟨chart, core, hSpec, hPost⟩ := parent.existsShiftedVerticalImageCoreCover sub hSub hScale
    (shift ∘ q) hShift decode hDecode test baseTests tests hTests hInherit hK
    (fun x hx ↦ (hCube x hx).1) hBase hU hTube hClosed hPatch child childCore
    (fun j ↦ ⟨(hChild j).1, (hChild j).2.1⟩) hCover
    (fun j ↦ ⟨(hChild j).2.2.1, (hChild j).2.2.2.1⟩)
    (fun j ↦ (hChild j).2.2.2.2.2.trans Set.inter_subset_right)
  refine ⟨τ, N, U, hτ, hN, hCenter, hU, hDomain, A, hA, chart, core, ?_, ?_⟩
  · intro j
    obtain ⟨hCompact, hInside, hGen, hOrd, hScalar, hInherited, hImage⟩ := hSpec j
    have hSize : (chart j).generalizedDim + (chart j).ordinaryDim ≤ dim := by
      rw [hGen, hOrd]
      exact (hChild j).2.2.2.2.1.trans hDim
    exact ⟨hCompact, hInside, hScalar, hInherited, hSize, hImage⟩
  · intro x hx hNear t ht
    exact hPost (x, t) (hPatchCover x hx hNear t ht)

/-- If the lower coefficients vanish, a prepared
cylinder is covered by the two signed charts of its vertical monomial. -/
private lemma existsVerticalMonomialCylinderCover {n k a degree : ℕ}
    {K : Set (MixedAxes (Fin n) (Fin k))} (hK : IsCompact K) (hKPos : ∀ x ∈ K, 0 ≤ x.1)
    {τ : ℝ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    {W : Set (MixedAxes (Fin a) (Fin k) × ℝ)} (hW : IsOpen W)
    (leading : MixedAxes (Fin a) (Fin k) × ℝ → ℝ) (hLeading : AnalyticOnNhd ℝ leading W)
    {U : Set (MixedAxes (Fin n) (Fin k) × ℝ)} (hU : IsOpen U)
    (hCylinder : ∀ x ∈ K, ∀ t : ℝ, |t| ≤ τ → (x, t) ∈ U ∧
      (monomialFeatureLift powers x, t) ∈ W ∧ leading (monomialFeatureLift powers x, t) ≠ 0)
    (test : MixedAxes (Fin n) (Fin k) × ℝ → ℝ)
    (hExpansion : ∀ x t, (x, t) ∈ U → 0 ≤ x.1 →
      test (x, t) = t ^ degree * leading (monomialFeatureLift powers x, t)) :
    ∃ (chart : Bool → MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
      (core : ∀ b, Set (MixedAxes (Fin (chart b).generalizedDim) (Fin (chart b).ordinaryDim))),
      (∀ b, IsCompact (core b) ∧ core b ⊆ (chart b).domain ∧
        (chart b).generalizedDim = n + 1 ∧ (chart b).ordinaryDim = k ∧
        Nonempty (MixedFeatureFactor (chart b) test) ∧
        (∀ j : Fin n, Nonempty (MixedFeatureFactor (chart b) (fun z ↦ z.1.1 j))) ∧
        (chart b).eval '' (chart b).domain ⊆ U ∩ {z | 0 ≤ z.1.1}) ∧
      ∀ z ∈ K ×ˢ Set.Icc (-τ) τ, ∃ b, z ∈ (chart b).eval '' core b := by
  -- The first generalized coordinate is the unsigned height; all tail axes keep their old rows.
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let axis (i j : Fin (n + 1)) : ℝ := if j = i then 1 else 0
  let readP (b : Bool) (y : MixedAxes (Fin (n + 1)) (Fin k)) : MixedAxes (Fin n) (Fin k) × ℝ :=
    ((fun i ↦ y.1 i.succ, y.2), sign b * y.1 0)
  let insert (z : MixedAxes (Fin n) (Fin k) × ℝ) : MixedAxes (Fin (n + 1)) (Fin k) :=
    (Fin.cons z.2 z.1.1, z.1.2)
  let extra (i : Fin (a + (n + 1))) : Fin (n + 1) → ℝ :=
    Fin.append (fun j ↦ Fin.cons 0 (powers j)) axis i
  have hExtra (i j) : 0 ≤ extra i j := by
    induction i using Fin.addCases with
    | left i =>
      dsimp only [extra]
      rw [Fin.append_left]
      induction j using Fin.cases with
      | zero => simp only [Fin.cons_zero, le_rfl]
      | succ j => exact hPowers i j
    | right i =>
      simpa only [extra, Fin.append_right, axis] using
        (ite_nonneg (p := j = i) zero_le_one le_rfl :
          0 ≤ if j = i then (1 : ℝ) else 0)
  let coordinates (b : Bool) (z : MixedAxes (Fin (a + (n + 1))) (Fin k)) :=
    readP b (fun i ↦ z.1 (i.natAdd a), z.2)
  let feature (b : Bool) (z : MixedAxes (Fin (a + (n + 1))) (Fin k)) :
      MixedAxes (Fin a) (Fin k) × ℝ := ((fun i ↦ z.1 (i.castAdd (n + 1)), z.2), (coordinates b z).2)
  have hCoordinates (b z) : AnalyticAt ℝ (coordinates b) z :=
    ((AnalyticAt.pi fun i : Fin n ↦ analyticAt_mixedFeatureProjection (i.succ.natAdd a) z).prod
      analyticAt_snd).prod (analyticAt_const.mul (analyticAt_mixedFeatureProjection (Fin.natAdd a 0) z))
  have hFeature (b z) : AnalyticAt ℝ (feature b) z :=
    ((AnalyticAt.pi fun i : Fin a ↦ analyticAt_mixedFeatureProjection (i.castAdd (n + 1)) z).prod
      analyticAt_snd).prod (analyticAt_snd.comp (hCoordinates b z))
  have hEval (b y) : coordinates b (monomialFeatureLift extra y) = readP b y := by
    -- Coordinate rows read the physical coordinates, including at height zero.
    have hAxis (i : Fin (n + 1)) : (∏ j, y.1 j ^ axis i j) = y.1 i :=
      (monomialFeatureLift_axis (fun _ ↦ 1) y i).trans (Real.rpow_one _)
    simp only [coordinates, readP, monomialFeatureLift, extra, Fin.append_right, hAxis]
  have hRead (b y) : feature b (monomialFeatureLift extra y) =
      (monomialFeatureLift powers (readP b y).1, (readP b y).2) := by
    have hHeight : (coordinates b (monomialFeatureLift extra y)).2 = (readP b y).2 :=
      congrArg Prod.snd (hEval b y)
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) rfl) hHeight
    simp only [feature, extra, readP, monomialFeatureLift, Fin.append_left, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Real.rpow_zero, one_mul]
  have hInsert : Continuous insert :=
    (continuous_pi fun j ↦ Fin.cases continuous_snd (fun i ↦
      ((continuous_apply i).comp continuous_fst).comp continuous_fst) j).prodMk
      (continuous_snd.comp continuous_fst)
  let coreParam := insert '' (K ×ˢ Set.Icc 0 τ)
  have hCoreParam : IsCompact coreParam := (hK.prod isCompact_Icc).image hInsert
  have hSign (b) : |sign b| = 1 := by
    cases b
    · norm_num [sign]
    · norm_num [sign]
  have hSignNe (b) : sign b ≠ 0 := by
    intro hb
    have h : (0 : ℝ) = 1 := by simpa only [hb, abs_zero] using hSign b
    exact zero_ne_one h
  have hReadPInsert (b) (x : MixedAxes (Fin n) (Fin k)) (s : ℝ) :
      readP b (insert (x, s)) = (x, sign b * s) := by
    simp only [insert, readP, Fin.cons_zero, Fin.cons_succ, Prod.mk.eta]
  -- On each sign use the single monomial row of degree `degree` for the scalar.
  let bank : Option (Fin n) → (MixedAxes (Fin n) (Fin k) × ℝ → ℝ) :=
    fun i ↦ i.elim test (fun j z ↦ z.1.1 j)
  have hChart (b : Bool) : ∃ (chart : MixedFeatureChart (MixedAxes (Fin n) (Fin k) × ℝ))
      (core : Set (MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim))),
      IsCompact core ∧ core ⊆ chart.domain ∧ chart.generalizedDim = n + 1 ∧ chart.ordinaryDim = k ∧
      (∀ i, Nonempty (MixedFeatureFactor chart (bank i))) ∧
      chart.eval '' core = readP b '' coreParam ∧
      chart.eval '' chart.domain ⊆ U ∩ {z | 0 ≤ z.1.1} := by
    let O := readP b ⁻¹' U
    let V := feature b ⁻¹' W
    have hO : IsOpen O := hU.preimage (((continuous_pi fun i ↦
      (continuous_apply (Fin.succ i)).comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_const.mul ((continuous_apply 0).comp continuous_fst)))
    have hV : IsOpen V := hW.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hFeature b z).continuousAt)
    let row : Option (Fin n) → Fin (n + 1) → ℝ :=
      fun i ↦ i.elim (fun j ↦ (degree : ℝ) * axis 0 j) (fun l ↦ axis l.succ)
    let unit : Option (Fin n) → MixedAxes (Fin (a + (n + 1))) (Fin k) → ℝ :=
      fun i ↦ i.elim (fun z ↦ sign b ^ degree * leading (feature b z)) (fun _ _ ↦ 1)
    have hAxisPos (i j) : 0 ≤ axis i j := ite_nonneg zero_le_one le_rfl
    have hRow (i) : 0 ≤ row i := by
      cases i with
      | none => exact fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hAxisPos _ j)
      | some i => exact hAxisPos i.succ
    have hUnit (i) : AnalyticOnNhd ℝ (unit i) V := by
      cases i with
      | none => exact fun z hz ↦ analyticAt_const.mul ((hLeading _ hz).comp (hFeature b z))
      | some i => exact fun _ _ ↦ analyticAt_const
    have hValid (y) (hy : y ∈ coreParam) : y ∈ O ∩ {y | 0 ≤ y.1} ∧
        monomialFeatureLift extra y ∈ V ∧ leading (feature b (monomialFeatureLift extra y)) ≠ 0 := by
      obtain ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ := hy
      have hHeight : |sign b * s| ≤ τ := by
        simpa only [abs_mul, hSign, one_mul, abs_of_nonneg hs.1] using hs.2
      have hCyl := hCylinder x hx (sign b * s) hHeight
      have hPos : 0 ≤ (insert (x, s)).1 := by
        intro i
        induction i using Fin.cases with
        | zero => exact hs.1
        | succ i => exact hKPos x hx i
      refine ⟨⟨?_, hPos⟩, ?_, ?_⟩
      · exact Set.mem_preimage.mpr ((hReadPInsert b x s).symm ▸ hCyl.1)
      · rw [Set.mem_preimage, hRead, hReadPInsert]
        exact hCyl.2.1
      · rw [hRead, hReadPInsert]
        exact hCyl.2.2
    have hNonzero (i y) (hy : y ∈ coreParam) : unit i (monomialFeatureLift extra y) ≠ 0 := by
      cases i with
      | none => exact mul_ne_zero (pow_ne_zero _ (hSignNe b)) (hValid y hy).2.2
      | some i => exact one_ne_zero
    have hFactor (i y) (hy : y ∈ O ∩ {y | 0 ≤ y.1}) (_ : monomialFeatureLift extra y ∈ V) :
        bank i (coordinates b (monomialFeatureLift extra y)) =
          unit i (monomialFeatureLift extra y) * ∏ j, y.1 j ^ row i j := by
      rw [hEval]
      cases i with
      | none =>
        have hPow : (∏ j, y.1 j ^ row none j) = y.1 0 ^ degree := by
          simp only [Fin.prod_univ_succ, row, Option.elim_none, axis, ite_true,
            Fin.succ_ne_zero, ite_false, mul_zero, mul_one, Real.rpow_zero,
            Finset.prod_const_one, Real.rpow_natCast]
        have he := hExpansion (readP b y).1 (readP b y).2 hy.1 (fun j ↦ hy.2 j.succ)
        rw [← hRead] at he
        calc
          bank none (readP b y) = (sign b * y.1 0) ^ degree * leading (feature b (monomialFeatureLift extra y)) := he
          _ = _ := by
            rw [hPow, mul_pow, mul_right_comm]
            rfl
      | some i =>
        have hProd : (∏ j, y.1 j ^ row (some i) j) = y.1 i.succ :=
          (monomialFeatureLift_axis (fun _ ↦ 1) y i.succ).trans (Real.rpow_one _)
        simp only [bank, unit, readP, Option.elim_some, one_mul, hProd]
    obtain ⟨chart, core, hCompact, hInside, hg, ho, hFactors, hCore, hDomain⟩ :=
      existsMonomialUnitCoreChart extra hExtra (coordinates b) hV (fun z _ ↦ hCoordinates b z)
        bank unit row hRow hUnit hCoreParam hO (fun y hy ↦ (hValid y hy).1)
        (fun y hy ↦ (hValid y hy).2.1) hNonzero hFactor
    refine ⟨chart, core, hCompact, hInside, hg, ho, hFactors, ?_, ?_⟩
    · rw [hCore]
      exact Set.image_congr fun y _ ↦ hEval b y
    · rintro z hz
      obtain ⟨y, hy, rfl⟩ := hDomain hz
      rw [Function.comp_apply, hEval]
      exact ⟨hy.1, fun i ↦ hy.2 i.succ⟩
  choose chart core hCompact hInside hGen hOrd hFactors hCore hDomain using hChart
  refine ⟨chart, core, fun b ↦ ⟨hCompact b, hInside b, hGen b, hOrd b, hFactors b none,
    fun i ↦ hFactors b (some i), hDomain b⟩, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hs : |t| ∈ Set.Icc 0 τ := ⟨abs_nonneg _, abs_le.mpr ht⟩
  have hLift : insert (x, |t|) ∈ coreParam := ⟨(x, |t|), ⟨hx, hs⟩, rfl⟩
  by_cases ht₀ : 0 ≤ t
  · refine ⟨true, (hCore true).symm ▸ ⟨_, hLift, ?_⟩⟩
    rw [hReadPInsert, abs_of_nonneg ht₀]
    simp only [sign, ite_true, one_mul]
  · refine ⟨false, (hCore false).symm ▸ ⟨_, hLift, ?_⟩⟩
    rw [hReadPInsert, abs_of_neg (lt_of_not_ge ht₀)]
    simp only [sign, Bool.false_eq_true, ite_false, neg_one_mul, neg_neg]

/-- Finite compact patch covers in encoded vertical
coordinates give a physical cover after decoding and undoing the shift. -/
private lemma existsPhysicalChartCoverOfVerticalPatches {n k count : ℕ}
    (test : MixedAxes (Fin n) (Fin (k + 1)) → ℝ)
    (encode : (Fin (k + 1) → ℝ) → (Fin k → ℝ) × ℝ)
    (decode : (Fin k → ℝ) × ℝ → (Fin (k + 1) → ℝ))
    (hEncode : ContinuousAt encode 0) (hEncode₀ : encode 0 = 0)
    (hInverse : Function.LeftInverse decode encode)
    (shift : MixedAxes (Fin n) (Fin k) → ℝ) (hShift : ContinuousAt shift 0) (hShift₀ : shift 0 = 0)
    {O : Set (MixedAxes (Fin n) (Fin k))} (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (τ : Fin count → ℝ) (hτ : ∀ j, 0 < τ j) (size : Fin count → ℕ)
    (chart : ∀ j, Fin (size j) → MixedFeatureChart (MixedAxes (Fin n) (Fin (k + 1))))
    (core : ∀ j i, Set (MixedAxes (Fin (chart j i).generalizedDim) (Fin (chart j i).ordinaryDim)))
    (hSpec : ∀ j i, IsCompact (core j i) ∧ core j i ⊆ (chart j i).domain ∧
      Nonempty (MixedFeatureFactor (chart j i) test) ∧
      (∀ l : Fin n, Nonempty (MixedFeatureFactor (chart j i) (fun z ↦ z.1 l))) ∧
      (chart j i).generalizedDim + (chart j i).ordinaryDim ≤ n + (k + 1) ∧
      (chart j i).eval '' (chart j i).domain ⊆ {x | 0 ≤ x.1})
    (hCover : ∀ x ∈ O, 0 ≤ x.1 → ∃ j, ∀ t : ℝ, |t| ≤ τ j →
      ∃ i, (x.1, decode (x.2, shift x + t)) ∈ (chart j i).eval '' core j i) :
    HasPhysicalChartCover test Set.univ := by
  -- At the origin both the encoded base and the adjusted height vanish.
  let base (x : MixedAxes (Fin n) (Fin (k + 1))) : MixedAxes (Fin n) (Fin k) :=
    (x.1, (encode x.2).1)
  let height (x : MixedAxes (Fin n) (Fin (k + 1))) := (encode x.2).2 - shift (base x)
  have hOrdinary : ContinuousAt (encode ∘ Prod.snd) (0 : MixedAxes (Fin n) (Fin (k + 1))) :=
    hEncode.comp_of_eq continuous_snd.continuousAt rfl
  have hBase : ContinuousAt base 0 := continuous_fst.continuousAt.prodMk
    (continuous_fst.continuousAt.comp hOrdinary)
  have hBase₀ : base 0 = 0 := by simp only [base, Prod.fst_zero, Prod.snd_zero, hEncode₀, Prod.mk_zero_zero]
  have hHeight : ContinuousAt height 0 :=
    (continuous_snd.continuousAt.comp hOrdinary).sub
      (hShift.comp_of_eq hBase hBase₀)
  have hHeight₀ : height 0 = 0 := by simp only [height, Prod.snd_zero, hEncode₀, hBase₀, hShift₀, sub_zero]
  have hBaseNear : base ⁻¹' O ∈ 𝓝 0 := hBase (hO.mem_nhds (hBase₀.symm ▸ hO₀))
  have hSmall (j : Fin count) : ∀ᶠ x in 𝓝 0, |height x| ≤ τ j := by
    have hAt : |height 0| < τ j := by simpa only [hHeight₀, abs_zero] using hτ j
    exact (hHeight.abs.eventually_lt continuousAt_const hAt).mono fun _ h ↦ h.le
  have hNear : base ⁻¹' O ∩ ⋂ j : Fin count, {x | |height x| ≤ τ j} ∈ 𝓝 0 :=
    Filter.inter_mem hBaseNear (Filter.iInter_mem.mpr hSmall)
  obtain ⟨U, hValid, hU, hU₀⟩ := mem_nhds_iff.mp hNear
  -- Flatten the finite family after shrinking simultaneously for all height bounds.
  let idx := Fintype.equivFin (Σ j : Fin count, Fin (size j))
  refine ⟨U, hU, hU₀, _, fun p ↦ chart (idx.symm p).1 (idx.symm p).2,
    fun p ↦ core (idx.symm p).1 (idx.symm p).2, ?_, ?_⟩
  · intro p
    obtain ⟨hCompact, hInside, hScalar, hCoord, hDim, hDomain⟩ :=
      hSpec (idx.symm p).1 (idx.symm p).2
    exact ⟨hCompact, hInside, hScalar, hCoord, hDim, fun z hz ↦ ⟨Set.mem_univ _, hDomain hz⟩⟩
  · intro x hx hPos
    have hMem := hValid hx
    obtain ⟨j, hj⟩ := hCover (base x) hMem.1 hPos
    have hBound : |height x| ≤ τ j := Set.mem_iInter.mp hMem.2 j
    obtain ⟨i, hi⟩ := hj (height x) hBound
    have hDecode : ((base x).1, decode ((base x).2, shift (base x) + height x)) = x := by
      have hSum : shift (base x) + height x = (encode x.2).2 := add_sub_cancel _ _
      rw [hSum]
      exact Prod.ext rfl (hInverse x.2)
    rw [hDecode] at hi
    let key : Σ j : Fin count, Fin (size j) := ⟨j, i⟩
    let covered (p : Σ j : Fin count, Fin (size j)) := x ∈ (chart p.1 p.2).eval '' core p.1 p.2
    have hCovered : covered (idx.symm (idx key)) :=
      Eq.mpr (congrArg covered (idx.symm_apply_apply key)) hi
    exact ⟨idx key, hCovered⟩

/-- Finitely many positive height bounds admit a common
positive bound, including when the indexing type is empty. -/
private lemma existsCommonVerticalHeight {B : Type*} [Finite B] (τ : B → ℝ)
    (hτ : ∀ b, 0 < τ b) : ∃ r : ℝ, 0 < r ∧ ∀ b, r ≤ τ b := by
  -- Put a closed interval inside the intersection of the open height intervals.
  have hNear (b : B) : Metric.ball (0 : ℝ) (τ b) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (hτ b)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (Filter.iInter_mem.mpr hNear)
  refine ⟨r / 2, half_pos hr, fun b ↦ ?_⟩
  have hMid : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hIn := Set.mem_iInter.mp (hBall (Metric.mem_ball.mpr hMid)) b
  have hDist := Metric.mem_ball.mp hIn
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)] at hDist
  exact hDist.le

/-- A base-chart core admits a finite decoded vertical
cover over a common positive height interval near the specified physical fiber. -/
private lemma MixedFeatureChart.existsDecodedVerticalCoreFamily {E Y F I : Type*} {X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MetricSpace X]
    (parent : MixedFeatureChart E) {dim d : ℕ}
    (hDim : parent.generalizedDim + parent.ordinaryDim + 1 ≤ dim)
    (hSmaller : ∀ m < dim, HasLocalPhysicalNormalization m)
    (hOrder : ∀ r < d + 1, HasRegularPhysicalNormalization dim r)
    (physical : E → X) (hPhysical : Continuous physical) (center : X)
    (q : E → Y) (hQ : ∀ z, AnalyticAt ℝ q z) (shift : Y → ℝ)
    (hShift : AnalyticOnNhd ℝ (shift ∘ q ∘ parent.coordinates) parent.featureOpen)
    (decode : E × ℝ → F) (hDecode : ∀ z, AnalyticAt ℝ decode z)
    (test : F → ℝ) (baseTests : I → E → ℝ) (tests : I → F → ℝ)
    (hTests : ∀ i z, tests i (decode z) = baseTests i z.1)
    (hInherit : ∀ i, Nonempty (MixedFeatureFactor parent (baseTests i)))
    {S : Set F} (hImage : ∀ z ∈ parent.eval '' parent.domain, ∀ t, decode (z, t) ∈ S)
    (hFiber : ∀ z ∈ parent.eval '' parent.domain, physical z = center → q z = 0)
    (lower : ℕ → Y → ℝ) (leading : Y × ℝ → ℝ) {V : Set (Y × ℝ)} (hV : IsOpen V)
    (hLeading : AnalyticOnNhd ℝ leading V) (hNe : ∀ z ∈ V, leading z ≠ 0)
    (hZeroSlice : ∀ z ∈ parent.featureOpen, (q (parent.coordinates z), 0) ∈ V)
    (hExpansion : ∀ z ∈ parent.eval '' parent.domain, ∀ t, (q z, t) ∈ V →
      test (decode (z, shift (q z) + t)) = t ^ (d + 1) * leading (q z, t) +
        ∑ i ∈ Finset.range d, t ^ i * lower i (q z))
    (hLowerZero : ∀ i < d, lower i 0 = 0)
    (factor : ∀ i : Fin d, MixedFeatureFactor parent (lower i ∘ q))
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain) :
    ∃ (N : Set X) (τ : ℝ), IsOpen N ∧ center ∈ N ∧ 0 < τ ∧
      ∃ (size : ℕ) (chart : Fin size → MixedFeatureChart F)
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          Nonempty (MixedFeatureFactor (chart j) test) ∧
          (∀ i, Nonempty (MixedFeatureFactor (chart j) (tests i))) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ dim ∧
          (chart j).eval '' (chart j).domain ⊆ S) ∧
        ∀ x ∈ K, physical (parent.eval x) ∈ N → ∀ t : ℝ, |t| ≤ τ →
          ∃ j, decode (parent.eval x, shift (q (parent.eval x)) + t) ∈ (chart j).eval '' core j := by
  classical
  by_cases hLive : ∃ i, (factor i).isZero = false
  · -- Keep the decoded families, not their split-domain children,
    -- when taking a common neighborhood over the weighted comparison cores.
    obtain ⟨degrees, hDegrees, B, hFinite, scale, sub, hScale, hSub, core, least,
      residual, index, rows, read, unit, hRows, hRead, hLeast, hResidual, hIndex, hCore,
      hBase, hUnit, hAttained, hLift, hCoefficients, hVan, hCover⟩ :=
      parent.existsLiveTaylorCoefficientCores q lower hLowerZero factor hLive hK hInside
    let compare (b : B) (x : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)) :
        MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) :=
      (fun i ↦ scale * (monomialFeatureLift (sub b) x).1 i, x.2)
    have hDomain (b) (x) (hx : x ∈ core b) : compare b x ∈ parent.domain :=
      hInside (hBase b x hx).2
    choose τ N D hτ hN hCenter _hD hOpenDomain A hA chart post hSpec hPost using fun b ↦
      parent.existsLiveShiftedVerticalCoreCover hDim hSmaller hOrder physical hPhysical center
        q hQ shift hShift decode hDecode test baseTests tests hTests hInherit lower leading hV
        hLeading hNe hZeroSlice hExpansion (sub b) (hSub b) hScale (rows b) (hRows b)
        (read b) (hRead b) (least b) (hLeast b) (residual b) (hResidual b) (hIndex b).2
        degrees hDegrees (hIndex b).1 (unit b) (hUnit b) (hCore b) (fun x hx ↦ (hBase b x hx).1)
        (hAttained b) (hDomain b) (hLift b) (hCoefficients b)
        (fun x hx h ↦ hVan b x hx (hFiber _ ⟨_, hDomain b x hx, rfl⟩ h))
    obtain ⟨r, hr, hBound⟩ := existsCommonVerticalHeight τ hτ
    obtain ⟨size, ⟨number⟩⟩ := Finite.exists_equiv_fin (Σ b, A b)
    let charts (j : Fin size) := chart (number.symm j).1 (number.symm j).2
    let cores (j : Fin size) := post (number.symm j).1 (number.symm j).2
    refine ⟨⋂ b, N b, r, isOpen_iInter_of_finite hN, Set.mem_iInter.mpr hCenter, hr,
      size, charts, cores, ?_, ?_⟩
    · intro j
      obtain ⟨hc, hd, hs, ht, hm, hi⟩ := hSpec (number.symm j).1 (number.symm j).2
      refine ⟨hc, hd, hs, ht, hm, fun z hz ↦ ?_⟩
      obtain ⟨⟨x, t⟩, hx, rfl⟩ := hi hz
      exact hImage _ ⟨_, hOpenDomain (number.symm j).1 x t hx.1 hx.2, rfl⟩ _
    · intro x hx hNear t ht
      rw [hCover] at hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      obtain ⟨y, hy, hyx⟩ := hb
      have hCompareEq : compare b y = x := hyx
      have hNearB : physical (parent.eval (compare b y)) ∈ N b := by
        rw [hCompareEq]
        exact Set.mem_iInter.mp hNear b
      obtain ⟨i, hi⟩ := hPost b y hy hNearB t (ht.trans (hBound b))
      let key : Σ b, A b := ⟨b, i⟩
      refine ⟨number key, ?_⟩
      let covered (k : Σ b, A b) : Prop :=
        decode (parent.eval x, shift (q (parent.eval x)) + t) ∈ (chart k.1 k.2).eval '' post k.1 k.2
      have hCovered : covered key := by
        simpa only [covered, key, Function.comp_apply, hyx] using hi
      exact Eq.mpr (congrArg covered (number.symm_apply_apply key)) hCovered
  · -- With no live coefficient, prepare the unchanged base and only split the height.
    have hZero (x) (hx : x ∈ parent.domain) (i) (hi : i ∈ Finset.range d) :
        lower i (q (parent.eval x)) = 0 := by
      let j : Fin d := ⟨i, Finset.mem_range.mp hi⟩
      have hFlag : (factor j).isZero = true := Bool.eq_true_of_not_eq_false (fun h ↦ hLive ⟨j, h⟩)
      simpa only [hFlag, ite_true, MixedFeatureChart.eval, Function.comp_apply, j] using
        (factor j).factor_eq x hx
    obtain ⟨W, U, hW, hU, hLead, hUnit, _, hInU, hInW, hDomain, hResidual⟩ :=
      parent.existsPreparedVerticalResidual ∅ (Finset.empty_subset _) q hQ shift decode test lower
        leading hV hLeading hNe hExpansion id continuous_id (fun _ h ↦ h) parent.powers
        parent.powers_nonneg id (fun _ ↦ analyticAt_id) (fun _ _ ↦ rfl) 0 (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun i hi ↦ (Finset.notMem_empty i hi).elim)
        (fun x _ hx i hi ↦ (hZero x hx i hi).trans (ite_eq_right (Finset.notMem_empty i)).symm)
    have hKPos (x) (hx : x ∈ K) : 0 ≤ x.1 := (hInside hx).2
    have hSlice (x) (hx : x ∈ K) : (x, 0) ∈ U :=
      hInU x 0 (hKPos x hx) (hInside hx)
        (hZeroSlice _ (parent.mapsTo_featureOpen (parent.domain_subset (hInside hx))))
    obtain ⟨τ, hτ, _, hTube, hCylinder⟩ :=
      existsPreparedVerticalCylinder hK parent.powers hU _ hUnit hSlice hInW
    let image (z : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) × ℝ) :=
      decode (parent.eval z.1, shift (q (parent.eval z.1)) + z.2)
    have hMonomial (x t) (hx : (x, t) ∈ U) (hp : 0 ≤ x.1) :=
      (hResidual x t hx hp).trans (add_eq_left.mpr Finset.sum_empty)
    obtain ⟨child, childCore, hSpec, hCover⟩ := existsVerticalMonomialCylinderCover
      hK hKPos parent.powers parent.powers_nonneg hW _ hLead hU hCylinder (test ∘ image) hMonomial
    let axis (i j : Fin parent.generalizedDim) : ℝ := if j = i then 1 else 0
    have hAxis (i j) : 0 ≤ axis i j := ite_nonneg zero_le_one le_rfl
    have hId (x : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)) :
        ((fun i ↦ 1 * (monomialFeatureLift axis x).1 i), x.2) = x :=
      Prod.ext (funext fun i ↦ (one_mul _).trans
        ((monomialFeatureLift_axis (fun _ ↦ 1) x i).trans (Real.rpow_one _))) rfl
    have hScalar (b : Bool) : Nonempty (MixedFeatureFactor (child b)
        (test ∘ fun z ↦ decode (parent.eval ((fun i ↦ 1 * (monomialFeatureLift axis z.1).1 i), z.1.2),
          shift (q (parent.eval ((fun i ↦ 1 * (monomialFeatureLift axis z.1).1 i), z.1.2))) + z.2))) := by
      simpa only [hId] using (hSpec b).2.2.2.2.1
    obtain ⟨chart, post, hPost, hPostCover⟩ := parent.existsShiftedVerticalImageCoreCover axis hAxis
      one_pos (shift ∘ q) hShift decode hDecode test baseTests tests hTests hInherit hK hKPos
      (fun x hx ↦ (hId x).symm ▸ hInside hx) hU hTube (hK.isClosed.prod isClosed_Icc)
      Set.Subset.rfl child childCore (fun b ↦ ⟨(hSpec b).1, (hSpec b).2.1⟩) hCover
      (fun b ↦ ⟨hScalar b, (hSpec b).2.2.2.2.2.1⟩) (fun b ↦ (hSpec b).2.2.2.2.2.2.trans Set.inter_subset_right)
    obtain ⟨size, ⟨number⟩⟩ := Finite.exists_equiv_fin Bool
    refine ⟨Set.univ, τ, isOpen_univ, Set.mem_univ _, hτ, size, chart ∘ number.symm,
      fun j ↦ post (number.symm j), ?_, ?_⟩
    · intro j
      let b := number.symm j
      obtain ⟨hc, hd, hg, ho, hs, ht, hi⟩ := hPost b
      have hSize : (chart b).generalizedDim + (chart b).ordinaryDim ≤ dim := by
        rw [hg, ho, (hSpec b).2.2.1, (hSpec b).2.2.2.1]
        omega
      refine ⟨hc, hd, hs, ht, hSize, fun z hz ↦ ?_⟩
      obtain ⟨⟨x, t⟩, hx, rfl⟩ := hi hz
      have hDom : x ∈ parent.domain := hDomain x t hx.1 hx.2
      simpa only [Function.comp_apply, hId] using hImage _ ⟨x, hDom, rfl⟩ (shift (q (parent.eval x)) + t)
    · intro x hx _ t ht
      obtain ⟨b, hb⟩ := hPostCover (x, t) ⟨hx, abs_le.mp ht⟩
      let covered (b : Bool) :=
        decode (parent.eval x, shift (q (parent.eval x)) + t) ∈ (chart b).eval '' post b
      have hCovered : covered b := by simpa only [Function.comp_apply, hId] using hb
      exact ⟨number b, Eq.mpr (congrArg covered (number.symm_apply_apply b)) hCovered⟩

/-- At positive ordinary order, vertical preparation
reduces normalization to lower dimension or strictly lower ordinary order. -/
private lemma existsSuccessorRegularPhysicalChartCover {dim d : ℕ}
    (hSmaller : ∀ m < dim, HasLocalPhysicalNormalization m)
    (hOrder : ∀ r < d + 1, HasRegularPhysicalNormalization dim r) :
    HasRegularPhysicalNormalization dim (d + 1) := by
  classical
  intro n k a hDim powers hPowers test hTest direction hDegree
  cases k with
  | zero =>
    -- With no ordinary axes every ordinary line is constant.
    have hLine : (fun t : ℝ ↦ test (monomialFeatureLift powers (mixedOrdinaryLine direction t))) =
        fun _ ↦ test (monomialFeatureLift powers 0) :=
      funext fun _ ↦ congrArg (test ∘ monomialFeatureLift powers)
        (Prod.ext rfl (Subsingleton.elim _ _))
    rw [hLine, analyticOrderAt_real_const] at hDegree
    split at hDegree
    · exact (ENat.natCast_ne_top (d + 1) hDegree.symm).elim
    · exact (Nat.succ_ne_zero d (by exact_mod_cast hDegree.symm)).elim
  | succ k =>
    -- Remove the pivot axis before asking for a factorized base cover.
    obtain ⟨decode, encode, shift, lower, leading, hDecode, hEncode, hLeft, hRight, hLine,
      hShift, hShiftZero, hLead, hUnit, hLower, hExpansion⟩ :=
      existsCenteredVerticalExpansionAlongDirection hTest direction hDegree
    obtain ⟨V, hV, hVZero, hShiftOn, _, hLeadOn, hUnitOn, hExpansionOn⟩ :=
      existsVerticalExpansionValidity hShift (fun i hi ↦ (hLower i hi).1) hLead hUnit hExpansion
    have hSmallerBase : n + k < dim := by omega
    obtain ⟨rows, q, physical, hQ, hPhysical, hRead, hCentered, hFiber, O, hO, hOZero,
      count, chart, core, hSpec, hCover⟩ := existsCenteredFactorizedVerticalBaseCover powers hPowers
        (fun hSize ↦ hSmaller _ (hSize.trans_lt hSmallerBase) rfl) shift lower hV hVZero hShiftOn
        (fun i hi ↦ (hLower i hi).1)
    let finish (z : MixedAxes (Fin (a + n)) (Fin k) × ℝ) : MixedAxes (Fin n) (Fin (k + 1)) :=
      ((physical z.1).1, decode ((physical z.1).2, z.2))
    let centered (x : MixedAxes (Fin n) (Fin k)) : MixedAxes (Fin a) (Fin k) :=
      ((monomialFeatureLift powers x).1 - (monomialFeatureLift powers (0 : MixedAxes (Fin n) (Fin k))).1,
        x.2)
    have hFinish (z) : AnalyticAt ℝ finish z :=
      (analyticAt_fst.comp ((hPhysical z.1).comp analyticAt_fst)).prod
        ((hDecode _).comp ((analyticAt_snd.comp ((hPhysical z.1).comp analyticAt_fst)).prod analyticAt_snd))
    have hScalar (z) (hz : z ∈ monomialFeatureLift rows '' {x | 0 ≤ x.1}) (t : ℝ) (ht : (q z, t) ∈ V) :
        (test ∘ monomialFeatureLift powers) (finish (z, shift (q z) + t)) =
          t ^ (d + 1) * leading (q z, t) + ∑ i ∈ Finset.range d, t ^ i * lower i (q z) := by
      obtain ⟨x, _, rfl⟩ := hz
      have hSame : q (monomialFeatureLift rows x) = centered x := hCentered x
      have hUndo : (monomialFeatureLift powers (0 : MixedAxes (Fin n) (Fin (k + 1)))).1 +
          (centered x).1 = (monomialFeatureLift powers x).1 := add_sub_cancel _ _
      have hEval := hExpansionOn _ ht
      rw [hSame] at hEval ⊢
      simp only [monomialFeatureLift] at hUndo
      simp only [Function.comp_apply, finish, hRead]
      simpa only [monomialFeatureLift, hUndo] using hEval
    -- Choose a decoded cover over each base core, then shrink the base once.
    have hSize (j : Fin count) : (chart j).generalizedDim + (chart j).ordinaryDim + 1 ≤ dim := by
      have hBaseSize := (hSpec j).2.2.2.2.1
      omega
    have hImage (j : Fin count) (z) (hz : z ∈ (chart j).eval '' (chart j).domain) (t : ℝ) :
        finish (z, t) ∈ {x | 0 ≤ x.1} := by
      obtain ⟨x, hx, rfl⟩ := (hSpec j).2.2.2.2.2.1 hz
      simpa only [Set.mem_ofPred_eq, finish, hRead] using hx
    choose N τ hN hNZero hτ size child post hChild hPost using fun j ↦
      (chart j).existsDecodedVerticalCoreFamily
        (hSize j) hSmaller hOrder
        physical (continuous_iff_continuousAt.mpr fun z ↦ (hPhysical z).continuousAt)
        0 q hQ shift (hSpec j).2.2.2.2.2.2.2
        finish hFinish (test ∘ monomialFeatureLift powers) (fun i z ↦ (physical z).1 i)
        (fun i z ↦ z.1 i) (fun _ _ ↦ rfl) (hSpec j).2.2.2.1
        (hImage j)
        (fun z hz ↦ hFiber z ((hSpec j).2.2.2.2.2.1 hz)) lower leading hV hLeadOn hUnitOn
        (hSpec j).2.2.2.2.2.2.1 (fun z hz ↦ hScalar z ((hSpec j).2.2.2.2.2.1 hz))
        (fun i hi ↦ (hLower i hi).2) (fun i ↦ Classical.choice ((hSpec j).2.2.1 i))
        (hSpec j).1 (hSpec j).2.1
    let physicalShift := shift ∘ centered
    have hCenteredZero : centered 0 = 0 := by
      simp only [centered, sub_self, Prod.snd_zero, Prod.mk_zero_zero]
    have hCenteredContinuous : Continuous centered :=
      ((continuous_fst.comp (continuous_monomialFeatureLift hPowers)).sub continuous_const).prodMk
        continuous_snd
    have hDecodeZero : decode 0 = 0 := by
      simpa only [Prod.mk_zero_zero, zero_smul] using hLine 0
    have hEncodeZero : encode 0 = 0 := hDecodeZero ▸ hLeft 0
    refine existsPhysicalChartCoverOfVerticalPatches (test ∘ monomialFeatureLift powers) encode decode
      (hEncode 0).continuousAt hEncodeZero hRight physicalShift
      (hShift.continuousAt.comp_of_eq hCenteredContinuous.continuousAt hCenteredZero)
      ((congrArg shift hCenteredZero).trans hShiftZero)
      (hO.inter (isOpen_iInter_of_finite hN)) ⟨hOZero, Set.mem_iInter.mpr hNZero⟩
      τ hτ size child post ?_ ?_
    · intro j i
      obtain ⟨hc, hd, hs, ht, hm, hi⟩ := hChild j i
      exact ⟨hc, hd, hs, ht, hm.trans_eq hDim.symm, hi⟩
    · intro x hx hPos
      obtain ⟨j, y, hy, hyx⟩ := hCover x hx.1 hPos
      have hNear : physical ((chart j).eval y) ∈ N j := by
        rw [hyx, hRead]
        exact Set.mem_iInter.mp hx.2 j
      refine ⟨j, fun t ht ↦ ?_⟩
      obtain ⟨i, hi⟩ := hPost j y hy hNear t ht
      refine ⟨i, ?_⟩
      simpa only [hyx, finish, hRead, hCentered, centered, physicalShift, Function.comp_apply] using hi

/-- All finite ordinary orders at a fixed dimension
admit a physical cover assuming normalization in strictly smaller dimensions. -/
private lemma existsRegularPhysicalChartCover {dim : ℕ}
    (hSmaller : ∀ m < dim, HasLocalPhysicalNormalization m) (order : ℕ) :
    HasRegularPhysicalNormalization dim order := by
  -- The zero order is a unit; the successor consumes only smaller orders.
  induction order using Nat.strong_induction_on with
  | h order ih =>
    cases order with
    | zero =>
      intro n k a _ powers hPowers test hTest direction hOrder
      exact existsOrderZeroPhysicalChart powers hPowers test hTest direction hOrder Filter.univ_mem
    | succ d => exact existsSuccessorRegularPhysicalChartCover hSmaller ih

/-- Local covers of a residual over a compact fiber
give a finite scaled cover above a neighborhood of the fiber value. -/
private lemma MixedFeatureChart.existsScaledFiberCoreCover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    {K : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hK : IsCompact K) (hInside : K ⊆ parent.domain) (center : E)
    (test : E → ℝ) (residual : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) → ℝ)
    (weight : Fin parent.generalizedDim → ℝ) (hWeight : 0 ≤ weight)
    (hScale : ∀ y ∈ parent.domain, test (parent.eval y) = residual y * ∏ i, y.1 i ^ weight i)
    {inherited : Set (E → ℝ)} (hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g))
    (hLocal : ∀ y ∈ K, parent.eval y = center → HasPhysicalChartCoverAt residual y Set.univ) :
    ∃ (N : Set E), IsOpen N ∧ center ∈ N ∧
      ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart E)
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          Nonempty (MixedFeatureFactor (chart j) test) ∧
          (∀ g ∈ inherited, Nonempty (MixedFeatureFactor (chart j) g)) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ parent.generalizedDim + parent.ordinaryDim ∧
          (chart j).eval '' (chart j).domain ⊆ parent.eval '' parent.domain) ∧
        ∀ x ∈ K, parent.eval x ∈ N → ∃ j, parent.eval x ∈ (chart j).eval '' core j := by
  classical
  -- Check coverage on a closed patch inside each child neighborhood.
  let X := MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)
  let Fiber := {p : X // p ∈ K ∧ parent.eval p = center}
  choose V hV hCenter count child core hSpec hCover using
    fun p : Fiber ↦ hLocal p.val p.property.1 p.property.2
  have hSmall (p : Fiber) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall p.val r ⊆ V p := by
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp ((hV p).mem_nhds (hCenter p))
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall⟩
  choose radius hRadius hBall using hSmall
  have hContinuous : ContinuousOn parent.eval K := parent.continuousOn_eval.mono
    (fun _ hx ↦ parent.mapsTo_featureOpen (parent.domain_subset (hInside hx)))
  obtain ⟨patches, N, hN, hNCenter, hPatchCover⟩ := IsCompact.exists_finset_cover_near_fiber hK hContinuous
    (U := fun p : Fiber ↦ Metric.ball p.val (radius p)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx hEq ↦ ⟨⟨x, hx, hEq⟩, Metric.mem_ball_self (hRadius _)⟩)
  let patch (p : ↑patches) := K ∩ Metric.closedBall p.val.val (radius p.val)
  have hSub (p : ↑patches) : patch p ⊆ parent.domain := fun _ hx ↦ hInside hx.1
  have hCoverPatch (p : ↑patches) (x) (hx : x ∈ patch p) :
      ∃ j, x ∈ (child p.val j).eval '' core p.val j :=
    hCover p.val x (hBall p.val hx.2) (hInside hx.1).2
  have hOrthant (p : ↑patches) (j) (x) (hx : x ∈ (child p.val j).domain) :
      0 ≤ ((child p.val j).eval x).1 := ((hSpec p.val j).2.2.2.2.2 ⟨x, hx, rfl⟩).2
  choose chart post hPost hPostCover using fun p : ↑patches ↦
    parent.exists_scaled_image_core_cover test residual weight hWeight hScale
      (hK.isClosed.inter Metric.isClosed_closedBall) (hSub p)
      (child p.val) (core p.val) (fun j ↦ ⟨(hSpec p.val j).1, (hSpec p.val j).2.1⟩)
      (hCoverPatch p) (fun j ↦ ⟨(hSpec p.val j).2.2.1, (hSpec p.val j).2.2.2.1⟩)
      (hOrthant p) hInherited
  -- Flatten only after the scaled charts share one output specification.
  let number := Fintype.equivFin (Σ p : ↑patches, Fin (count p.val))
  refine ⟨N, hN, hNCenter, _, fun j ↦ chart (number.symm j).1 (number.symm j).2,
    fun j ↦ post (number.symm j).1 (number.symm j).2, ?_, ?_⟩
  · intro j
    let p := (number.symm j).1
    let i := (number.symm j).2
    obtain ⟨hc, hd, _, hg, ho, hs, hi, hImage⟩ := hPost p i
    have hDim : (chart p i).generalizedDim + (chart p i).ordinaryDim ≤
        parent.generalizedDim + parent.ordinaryDim := by
      rw [hg, ho]
      exact (hSpec p.val i).2.2.2.2.1
    exact ⟨hc, hd, hs, hi, hDim, hImage⟩
  · intro x hx hNear
    obtain ⟨p, hp, hxp⟩ := hPatchCover x hx hNear
    let q : ↑patches := ⟨p, hp⟩
    have hMem : parent.eval x ∈ parent.eval '' patch q :=
      ⟨x, ⟨hx, Metric.ball_subset_closedBall hxp⟩, rfl⟩
    obtain ⟨j, hj⟩ := hPostCover q (parent.eval x) hMem
    let key : Σ p : ↑patches, Fin (count p.val) := ⟨q, j⟩
    let covered (i : Σ p : ↑patches, Fin (count p.val)) := parent.eval x ∈ (chart i.1 i.2).eval '' post i.1 i.2
    exact ⟨number key, (congrArg covered (number.symm_apply_apply key)).mpr hj⟩

/-- A square monomial comparison with bounded parameter
domain and image restricted to an open physical region. -/
private noncomputable def MixedFeatureChart.monomialComparison {n k : ℕ}
    (rows : Fin n → Fin n → ℝ) (hRows : ∀ i j, 0 ≤ rows i j) (radius : ℝ)
    (U : Set (MixedAxes (Fin n) (Fin k))) (hU : IsOpen U) : MixedFeatureChart (MixedAxes (Fin n) (Fin k)) :=
  { generalizedDim := n
    ordinaryDim := k
    featureCount := n
    powers := rows
    powers_nonneg := hRows
    openDomain := Metric.ball 0 radius ∩ monomialFeatureLift rows ⁻¹' U
    isOpen_openDomain := Metric.isOpen_ball.inter (hU.preimage (continuous_monomialFeatureLift hRows))
    enclosure := Metric.closedBall 0 radius ∩ Prod.fst ⁻¹' Set.Ici 0
    isCompact_enclosure := (isCompact_closedBall 0 radius).inter_right (isClosed_Ici.preimage continuous_fst)
    enclosure_nonneg := fun _ hx ↦ hx.2
    domain_subset := fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1.1, hx.2⟩
    featureOpen := Set.univ
    isOpen_featureOpen := isOpen_univ
    mapsTo_featureOpen := fun _ _ ↦ Set.mem_univ _
    coordinates := id
    analytic_coordinates := fun _ _ ↦ analyticAt_id }

/-- Evaluation of a square comparison is its monomial lift. -/
private lemma MixedFeatureChart.monomialComparison_eval {n k : ℕ}
    (rows : Fin n → Fin n → ℝ) (hRows : ∀ i j, 0 ≤ rows i j) (radius : ℝ)
    (U : Set (MixedAxes (Fin n) (Fin k))) (hU : IsOpen U) (x : MixedAxes (Fin n) (Fin k)) :
    (MixedFeatureChart.monomialComparison rows hRows radius U hU).eval x = monomialFeatureLift rows x := by
  -- The feature reader is the identity, so evaluation takes no further coordinates.
  rfl

/-- A square comparison factors each output coordinate
by the corresponding exponent row with constant unit `1`. -/
private lemma MixedFeatureChart.monomialComparison_coordinateFactor {n k : ℕ}
    (rows : Fin n → Fin n → ℝ) (hRows : ∀ i j, 0 ≤ rows i j) (radius : ℝ)
    (U : Set (MixedAxes (Fin n) (Fin k))) (hU : IsOpen U) (i : Fin n) :
    Nonempty (MixedFeatureFactor (MixedFeatureChart.monomialComparison rows hRows radius U hU)
      (fun x ↦ x.1 i)) := by
  -- Take the coordinate's exponent row and the everywhere nonzero constant unit.
  refine ⟨⟨false, rows i, hRows i, fun _ ↦ 1, fun _ _ ↦ analyticAt_const,
    fun _ _ ↦ one_ne_zero, ?_⟩⟩
  intro x _
  exact (one_mul (∏ j, x.1 j ^ rows i j)).symm

/-- The compact unit-box lifts of one square comparison
admit a scaled physical cover near the origin if the residual has local
covers along its origin fiber. -/
private lemma existsMonomialComparisonFiberCover {n k : ℕ}
    (rows : Fin n → Fin n → ℝ) (hRows : ∀ i j, 0 ≤ rows i j)
    {U : Set (MixedAxes (Fin n) (Fin k))} (hU : IsOpen U) {ε : ℝ}
    (hBall : Metric.closedBall 0 ε ⊆ U)
    (test residual : MixedAxes (Fin n) (Fin k) → ℝ) (least : Fin n → ℝ) (hLeast : 0 ≤ least)
    (hFactor : ∀ x : MixedAxes (Fin n) (Fin k), 0 ≤ x.1 → monomialFeatureLift rows x ∈ U →
      test (monomialFeatureLift rows x) = (∏ j, x.1 j ^ least j) * residual x)
    (hLocal : ∀ x : MixedAxes (Fin n) (Fin k), 0 ≤ x.1 → monomialFeatureLift rows x = 0 →
      HasPhysicalChartCoverAt residual x Set.univ) :
    ∃ (N : Set (MixedAxes (Fin n) (Fin k))), IsOpen N ∧ (0 : MixedAxes (Fin n) (Fin k)) ∈ N ∧
      ∃ (count : ℕ) (chart : Fin count → MixedFeatureChart (MixedAxes (Fin n) (Fin k)))
        (core : ∀ j, Set (MixedAxes (Fin (chart j).generalizedDim) (Fin (chart j).ordinaryDim))),
        (∀ j, IsCompact (core j) ∧ core j ⊆ (chart j).domain ∧
          Nonempty (MixedFeatureFactor (chart j) test) ∧
          (∀ i : Fin n, Nonempty (MixedFeatureFactor (chart j) (fun x ↦ x.1 i))) ∧
          (chart j).generalizedDim + (chart j).ordinaryDim ≤ n + k ∧
          (chart j).eval '' (chart j).domain ⊆ {x | 0 ≤ x.1}) ∧
        ∀ x : MixedAxes (Fin n) (Fin k), x.1 ∈ Set.Icc 0 1 → ‖x.2‖ ≤ 1 →
          monomialFeatureLift rows x ∈ N ∩ Metric.closedBall 0 ε →
          ∃ j, monomialFeatureLift rows x ∈ (chart j).eval '' core j := by
  -- Restrict lifts by the closed physical ball, not by an open analytic region.
  let parent := MixedFeatureChart.monomialComparison rows hRows 2 U hU
  let K := (Set.Icc (0 : Fin n → ℝ) 1 ×ˢ Metric.closedBall (0 : Fin k → ℝ) 1) ∩
    monomialFeatureLift rows ⁻¹' Metric.closedBall 0 ε
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall 0 1)).inter_right
    (Metric.isClosed_closedBall.preimage (continuous_monomialFeatureLift hRows))
  have hInside : K ⊆ parent.domain := by
    intro x hx
    have hGen : ‖x.1‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.1.1.1 i)]
      exact hx.1.1.2 i
    have hOrd : ‖x.2‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1.2
    have hNorm : ‖x‖ ≤ 1 := max_le hGen hOrd
    have hBound : x ∈ Metric.ball 0 2 := by
      rw [Metric.mem_ball, dist_zero_right]
      have hOneTwo : (1 : ℝ) < 2 := one_lt_two
      exact hNorm.trans_lt hOneTwo
    exact ⟨⟨hBound, hBall hx.2⟩, hx.1.1.1⟩
  have hScale (x) (hx : x ∈ parent.domain) : test (parent.eval x) = residual x * ∏ i, x.1 i ^ least i :=
    (hFactor x hx.2 hx.1.2).trans (mul_comm _ _)
  let inherited := Set.range (fun i : Fin n ↦ fun x : MixedAxes (Fin n) (Fin k) ↦ x.1 i)
  have hInherit : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g) := by
    rintro g ⟨i, rfl⟩
    exact MixedFeatureChart.monomialComparison_coordinateFactor rows hRows 2 U hU i
  obtain ⟨N, hN, hNZero, count, chart, core, hSpec, hPost⟩ := parent.existsScaledFiberCoreCover
    hK hInside 0 test residual least hLeast hScale hInherit
    (fun x hx he ↦ hLocal x (hInside hx).2 he)
  refine ⟨N, hN, hNZero, count, chart, core, ?_, ?_⟩
  · intro j
    obtain ⟨hc, hd, hs, ht, hm, hi⟩ := hSpec j
    refine ⟨hc, hd, hs, fun i ↦ ht _ ⟨i, rfl⟩, hm, fun z hz ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hi hz
    have hNonneg : 0 ≤ (monomialFeatureLift rows x).1 := fun i ↦
      Finset.prod_nonneg (s := Finset.univ) fun l _ ↦ Real.rpow_nonneg (hx.2 l) (rows i l)
    have hEval : parent.eval x = monomialFeatureLift rows x :=
      MixedFeatureChart.monomialComparison_eval rows hRows 2 U hU x
    change 0 ≤ (parent.eval x).1
    rwa [hEval]
  · intro x hx hOrd hNear
    have hClosed : x.2 ∈ Metric.closedBall 0 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hOrd
    exact hPost x ⟨⟨hx, hClosed⟩, hNear.2⟩ hNear.1

/-- A centered mixed germ is normalized by least-row
comparisons, using regular normalization at zero lifts and face normalization
at the other points over the origin. -/
private lemma existsCenteredPhysicalChartCoverOfLeastRows {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (test : MixedAxes (Fin a) (Fin k) → ℝ)
    (hTest : AnalyticAt ℝ test (monomialFeatureLift powers 0))
    (hNonzero : ¬ ∀ᶠ x : MixedAxes (Fin n) (Fin k) in 𝓝 0, 0 ≤ x.1 →
      test (monomialFeatureLift powers x) = 0)
    (hRegular : ∀ r, HasRegularPhysicalNormalization (n + k) r)
    (hFace : ∀ {b : ℕ} (rows : Fin b → Fin n → ℝ), (∀ i j, 0 ≤ rows i j) →
      ∀ x : MixedAxes (Fin n) (Fin k), 0 ≤ x.1 → x.1 ≠ 0 →
      ∀ read : MixedAxes (Fin b) (Fin k) → ℝ, AnalyticAt ℝ read (monomialFeatureLift rows x) →
      HasPhysicalChartCoverAt (read ∘ monomialFeatureLift rows) x Set.univ) :
    HasPhysicalChartCover (test ∘ monomialFeatureLift powers) Set.univ := by
  classical
  obtain ⟨U, hU, hZero, B, hB, rays, hRays, hLift, hQuotient⟩ :=
    exists_least_row_comparison_quotients powers hPowers test hTest hNonzero
  obtain ⟨r, hr, hSmall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hZero)
  let ε := min (r / 2) 1
  have hε : 0 < ε := lt_min (half_pos hr) one_pos
  have hεOne : ε ≤ 1 := min_le_right _ _
  have hBall : Metric.closedBall 0 ε ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))).trans hSmall
  choose least bcount rows read hLeast hRows hQuot direction order hOrder using hQuotient
  let compare (b : B) := monomialFeatureLift (fun i j ↦ rays b j i) (κ := Fin k)
  have hLocal (b : B) (x) (hx : 0 ≤ x.1) (he : compare b x = 0) :
      HasPhysicalChartCoverAt (read b ∘ monomialFeatureLift (rows b)) x Set.univ := by
    have hValid : compare b x ∈ U := he.symm ▸ hZero
    have hAnalytic := (hQuot b x hx hValid).1
    -- The ordinary projection is unchanged by comparison, so a zero generalized lift is zero.
    by_cases hGen : x.1 = 0
    · have hOrd : x.2 = 0 := congrArg Prod.snd he
      have hAt : x = 0 := Prod.ext hGen hOrd
      subst x
      exact hRegular (order b) rfl (rows b) (hRows b) (read b) hAnalytic (direction b) (hOrder b)
    · exact hFace (rows b) (hRows b) x hx hGen (read b) hAnalytic
  choose N hN hNZero count chart core hSpec hCover using fun b ↦
    existsMonomialComparisonFiberCover (fun i j ↦ rays b j i) (fun i j ↦ hRays b j i) hU hBall
      (test ∘ monomialFeatureLift powers) (read b ∘ monomialFeatureLift (rows b)) (least b)
      (hLeast b) (fun x hx hIn ↦ (hQuot b x hx hIn).2) (hLocal b)
  -- Intersect the physical neighborhoods from all cones before choosing a lift.
  obtain ⟨bsize, ⟨enumerate⟩⟩ := Finite.exists_equiv_fin (Σ b, Fin (count b))
  refine ⟨Metric.ball 0 ε ∩ ⋂ b, N b, Metric.isOpen_ball.inter (isOpen_iInter_of_finite hN),
    ⟨Metric.mem_ball_self hε, Set.mem_iInter.mpr hNZero⟩, bsize,
    fun j ↦ chart (enumerate.symm j).1 (enumerate.symm j).2,
    fun j ↦ core (enumerate.symm j).1 (enumerate.symm j).2, ?_, ?_⟩
  · intro j
    obtain ⟨hc, hd, hs, ht, hm, hi⟩ := hSpec (enumerate.symm j).1 (enumerate.symm j).2
    exact ⟨hc, hd, hs, ht, hm, fun z hz ↦ ⟨Set.mem_univ _, hi hz⟩⟩
  · intro x hx hPos
    have hBound : ‖x‖ ≤ 1 := by
      have hxBall : dist x 0 < ε := Metric.mem_ball.mp hx.1
      rw [dist_zero_right] at hxBall
      exact hxBall.le.trans hεOne
    have hFst : ‖x.1‖ ≤ 1 := (le_max_left ‖x.1‖ ‖x.2‖).trans hBound
    have hSnd : ‖x.2‖ ≤ 1 := (le_max_right ‖x.1‖ ‖x.2‖).trans hBound
    have hUpper (i : Fin n) : x.1 i ≤ 1 := by
      have hi := (pi_norm_le_iff_of_nonneg zero_le_one).mp hFst i
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hPos i)] using hi
    have hCube : x.1 ∈ Set.Icc 0 1 := ⟨hPos, hUpper⟩
    obtain ⟨b, y, hy, hMap⟩ := hLift x.1 hCube
    have hCompare : compare b (y, x.2) = x := Prod.ext (funext hMap) rfl
    have hNear : compare b (y, x.2) ∈ N b ∩ Metric.closedBall 0 ε := by
      rw [hCompare]
      exact ⟨Set.mem_iInter.mp hx.2 b, Metric.ball_subset_closedBall hx.1⟩
    obtain ⟨j, hj⟩ := hCover b (y, x.2) hy hSnd hNear
    let key : Σ b, Fin (count b) := ⟨b, j⟩
    let covered (i : Σ b, Fin (count b)) := x ∈ (chart i.1 i.2).eval '' core i.1 i.2
    have hImageEq : monomialFeatureLift (fun i j ↦ rays b j i) (y, x.2) = x := hCompare
    have hCovered : covered key := by simpa only [covered, key, hImageEq] using hj
    exact ⟨enumerate key, (congrArg covered (enumerate.symm_apply_apply key)).mpr hCovered⟩

/-- Affine coordinates around an orthant face retain
its zero axes and translate the positive and ordinary axes. -/
private def affineFaceMap {n k r s : ℕ} (split : Fin n ≃ Fin r ⊕ Fin s)
    (center : MixedAxes (Fin n) (Fin k)) (x : MixedAxes (Fin r) (Fin (s + k))) :
    MixedAxes (Fin n) (Fin k) :=
  (fun j ↦ Sum.elim x.1 (fun i ↦ center.1 (split.symm (.inr i)) + x.2 (i.castAdd k)) (split j),
    fun j ↦ center.2 j + x.2 (j.natAdd s))

/-- The affine face map sends the origin to the center. -/
private lemma affineFaceMap_zero {n k r s : ℕ} (split : Fin n ≃ Fin r ⊕ Fin s)
    (center : MixedAxes (Fin n) (Fin k)) (hZero : ∀ i, center.1 (split.symm (.inl i)) = 0) :
    affineFaceMap split center 0 = center := by
  -- Retained coordinates have center zero, while the other coordinates are translated.
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ add_zero (center.2 j))
  cases hj : split j with
  | inl i =>
    have hAxis : split.symm (.inl i) = j := (congrArg split.symm hj.symm).trans (split.symm_apply_apply j)
    simpa only [affineFaceMap, hj, Sum.elim_inl, Prod.fst_zero, Pi.zero_apply, hAxis] using (hZero i).symm
  | inr i =>
    simp only [affineFaceMap, hj, Sum.elim_inr, Prod.snd_zero, Pi.zero_apply, add_zero]
    exact congrArg center.1 ((congrArg split.symm hj.symm).trans (split.symm_apply_apply j))

/-- Affine face coordinates are analytic at every parameter. -/
private lemma analyticAtAffineFaceMap {n k r s : ℕ} (split : Fin n ≃ Fin r ⊕ Fin s)
    (center : MixedAxes (Fin n) (Fin k)) (z : MixedAxes (Fin r) (Fin (s + k))) :
    AnalyticAt ℝ (affineFaceMap split center) z := by
  -- Each coordinate is either an unchanged projection or a translated projection.
  refine (AnalyticAt.pi fun j ↦ ?_).prod (AnalyticAt.pi fun j ↦ ?_)
  · cases hj : split j with
    | inl i => simpa only [affineFaceMap, hj, Sum.elim_inl] using analyticAt_mixedFeatureProjection i z
    | inr i =>
      have hAt : AnalyticAt ℝ (fun z : MixedAxes (Fin r) (Fin (s + k)) ↦ z.2 (i.castAdd k)) z :=
        ((ContinuousLinearMap.proj (i.castAdd k) : (Fin (s + k) → ℝ) →L[ℝ] ℝ).analyticAt z.2).comp analyticAt_snd
      have hTranslated : AnalyticAt ℝ
          (fun w : MixedAxes (Fin r) (Fin (s + k)) ↦ center.1 (split.symm (.inr i)) + w.2 (i.castAdd k)) z :=
        analyticAt_const.add hAt
      simpa only [affineFaceMap, hj, Sum.elim_inr] using hTranslated
  · exact analyticAt_const.add
      (((ContinuousLinearMap.proj (j.natAdd s) : (Fin (s + k) → ℝ) →L[ℝ] ℝ).analyticAt z.2).comp analyticAt_snd)

/-- The inverse affine face coordinates carry an
old orthant neighborhood to any prescribed neighborhood of the new origin. -/
private lemma affineFaceMap_relativeCover {n k r s : ℕ} (split : Fin n ≃ Fin r ⊕ Fin s)
    (center : MixedAxes (Fin n) (Fin k)) (hZero : ∀ i, center.1 (split.symm (.inl i)) = 0)
    {V : Set (MixedAxes (Fin r) (Fin (s + k)))} (hV : IsOpen V) (hVZero : 0 ∈ V) :
    ∃ W : Set (MixedAxes (Fin n) (Fin k)), IsOpen W ∧ center ∈ W ∧
      W ∩ {x | 0 ≤ x.1} ⊆ affineFaceMap split center '' (V ∩ {x | 0 ≤ x.1}) := by
  -- Read the retained coordinates and subtract the center from the translated coordinates.
  let back (y : MixedAxes (Fin n) (Fin k)) : MixedAxes (Fin r) (Fin (s + k)) :=
    (fun i ↦ y.1 (split.symm (.inl i)), Fin.append
      (fun i ↦ y.1 (split.symm (.inr i)) - center.1 (split.symm (.inr i))) (fun j ↦ y.2 j - center.2 j))
  have hBack : Continuous back := by
    refine (continuous_pi fun i ↦ (continuous_apply _).comp continuous_fst).prodMk ?_
    refine continuous_pi fun j ↦ ?_
    induction j using Fin.addCases with
    | left i =>
      have hSub : Continuous (fun y : MixedAxes (Fin n) (Fin k) ↦
          y.1 (split.symm (.inr i)) - center.1 (split.symm (.inr i))) :=
        ((continuous_apply (split.symm (.inr i))).comp continuous_fst).sub continuous_const
      simpa only [back, Fin.append_left] using hSub
    | right j =>
      have hSub : Continuous (fun y : MixedAxes (Fin n) (Fin k) ↦ y.2 j - center.2 j) :=
        ((continuous_apply j).comp continuous_snd).sub continuous_const
      simpa only [back, Fin.append_right] using hSub
  have hAt : back center = 0 := by
    refine Prod.ext (funext hZero) (funext fun j ↦ ?_)
    induction j using Fin.addCases with
    | left i => simp only [back, Fin.append_left, sub_self, Prod.snd_zero, Pi.zero_apply]
    | right j => simp only [back, Fin.append_right, sub_self, Prod.snd_zero, Pi.zero_apply]
  have hCenter : back center ∈ V := hAt.symm ▸ hVZero
  refine ⟨back ⁻¹' V, hV.preimage hBack, hCenter, ?_⟩
  rintro y ⟨hy, hPos⟩
  refine ⟨back y, ⟨hy, fun i ↦ hPos _⟩, Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
  · cases hj : split j with
    | inl i =>
      have hIndex := (congrArg split.symm hj.symm).trans (split.symm_apply_apply j)
      simp only [affineFaceMap, hj, Sum.elim_inl, back, hIndex]
    | inr i =>
      have hIndex := (congrArg split.symm hj.symm).trans (split.symm_apply_apply j)
      simp only [affineFaceMap, hj, Sum.elim_inr, back, Fin.append_left, hIndex, add_sub_cancel]
  · simp only [affineFaceMap, back, Fin.append_right, add_sub_cancel]

/-- Composing a centered cover with the affine face
chart retains the scalar and all old generalized coordinate factors. -/
private lemma MixedFeatureChart.existsAffineFaceImageCoreCover {n k r s : ℕ}
    (split : Fin n ≃ Fin r ⊕ Fin s) (center : MixedAxes (Fin n) (Fin k))
    (hZero : ∀ i, center.1 (split.symm (.inl i)) = 0)
    (hPositive : ∀ i, 0 < center.1 (split.symm (.inr i)))
    (hDim : r + (s + k) = n + k)
    (test : MixedAxes (Fin n) (Fin k) → ℝ)
    (hCover : HasPhysicalChartCover (test ∘ affineFaceMap split center) Set.univ) :
    HasPhysicalChartCoverAt test center Set.univ := by
  -- Keep the promoted affine units positive on the parent's entire compact enclosure.
  let X := MixedAxes (Fin r) (Fin (s + k))
  let face := affineFaceMap split center
  let positive (i : Fin s) (z : X) := center.1 (split.symm (.inr i)) + z.2 (i.castAdd k)
  let axis (i j : Fin r) : ℝ := if j = i then 1 else 0
  have hAxis (i j) : 0 ≤ axis i j := ite_nonneg zero_le_one le_rfl
  have hLift (x : X) : monomialFeatureLift axis x = x := Prod.ext
    (funext fun i ↦ (monomialFeatureLift_axis (fun _ ↦ 1) x i).trans (Real.rpow_one _)) rfl
  obtain ⟨V, hV, hVZero, count, chart, core, hSpec, hChildCover⟩ := hCover
  let valid := ⋂ i : Fin s, {x : X | 0 < positive i x}
  have hValid : IsOpen valid := isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (continuous_const.add ((continuous_apply (i.castAdd k)).comp continuous_snd))
  have hValidZero : (0 : X) ∈ valid := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    simpa only [Set.mem_ofPred_eq, positive, Prod.snd_zero, Pi.zero_apply, add_zero] using hPositive i
  obtain ⟨radius, hRadius, hBall⟩ := Metric.mem_nhds_iff.mp ((hV.inter hValid).mem_nhds ⟨hVZero, hValidZero⟩)
  let R := radius / 2
  have hR : 0 < R := half_pos hRadius
  let K := Metric.closedBall (0 : X) R ∩ {x | 0 ≤ x.1}
  let parent : MixedFeatureChart (MixedAxes (Fin n) (Fin k)) :=
    { generalizedDim := r
      ordinaryDim := s + k
      featureCount := r
      powers := axis
      powers_nonneg := hAxis
      openDomain := Metric.ball 0 R
      isOpen_openDomain := Metric.isOpen_ball
      enclosure := K
      isCompact_enclosure := (isCompact_closedBall 0 R).inter_right (isClosed_Ici.preimage continuous_fst)
      enclosure_nonneg := fun _ hx ↦ hx.2
      domain_subset := fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
      featureOpen := Set.univ
      isOpen_featureOpen := isOpen_univ
      mapsTo_featureOpen := fun _ _ ↦ Set.mem_univ _
      coordinates := face
      analytic_coordinates := fun z _ ↦ analyticAtAffineFaceMap split center z }
  have hEval (x : X) : parent.eval x = face x := congrArg face (hLift x)
  have hValidAt (x : X) (hx : x ∈ K) : x ∈ V ∩ valid :=
    hBall (Metric.closedBall_subset_ball (half_lt_self hRadius) hx.1)
  let inherited := Set.range (fun i : Fin n ↦ fun x : MixedAxes (Fin n) (Fin k) ↦ x.1 i)
  have hInherited : ∀ f ∈ inherited, Nonempty (MixedFeatureFactor parent f) := by
    rintro _ ⟨j, rfl⟩
    cases hj : split j with
    | inl i =>
      refine ⟨⟨false, axis i, hAxis i, fun _ ↦ 1, fun _ _ ↦ analyticAt_const,
        fun _ _ ↦ one_ne_zero, ?_⟩⟩
      intro x _
      change (parent.eval x).1 j = 1 * ∏ l, x.1 l ^ axis i l
      rw [hEval]
      simpa only [face, affineFaceMap, hj, Sum.elim_inl, one_mul, monomialFeatureLift] using
        (congrArg (fun y : X ↦ y.1 i) (hLift x)).symm
    | inr i =>
      refine ⟨⟨false, 0, fun _ ↦ le_rfl, positive i, ?_, ?_, ?_⟩⟩
      · intro z _
        exact analyticAt_const.add
          (((ContinuousLinearMap.proj (i.castAdd k) : (Fin (s + k) → ℝ) →L[ℝ] ℝ).analyticAt z.2).comp analyticAt_snd)
      · intro x hx
        have hPos : 0 < positive i x := Set.mem_iInter.mp (hValidAt x hx).2 i
        change positive i (monomialFeatureLift axis x) ≠ 0
        rw [hLift]
        exact hPos.ne'
      · intro x _
        change (parent.eval x).1 j = positive i (monomialFeatureLift axis x) * ∏ l, x.1 l ^ (0 : ℝ)
        rw [hEval, hLift]
        simp only [face, affineFaceMap, hj, Sum.elim_inr, positive, Real.rpow_zero, Finset.prod_const_one, mul_one]
  -- Restrict the children to a smaller closed ball and compose with weight zero.
  let patch := Metric.closedBall (0 : X) (R / 2) ∩ {x | 0 ≤ x.1}
  have hPatchClosed : IsClosed patch := Metric.isClosed_closedBall.inter (isClosed_Ici.preimage continuous_fst)
  have hPatch (x : X) (hx : x ∈ patch) : x ∈ parent.domain :=
    ⟨Metric.closedBall_subset_ball (half_lt_self hR) hx.1, hx.2⟩
  have hScaled (x : X) (_ : x ∈ parent.domain) : test (parent.eval x) =
      (test ∘ face) x * ∏ i : Fin r, x.1 i ^ (0 : ℝ) := by
    simp only [hEval, Function.comp_apply, Real.rpow_zero, Finset.prod_const_one, mul_one]
  have hLocal (x : X) (hx : x ∈ patch) : ∃ j, x ∈ (chart j).eval '' core j :=
    hChildCover x (hValidAt x (parent.domain_subset (hPatch x hx))).1 hx.2
  obtain ⟨post, out, hPost, hPostCover⟩ := parent.exists_scaled_image_core_cover test (test ∘ face) 0
    le_rfl hScaled hPatchClosed hPatch chart core (fun j ↦ ⟨(hSpec j).1, (hSpec j).2.1⟩) hLocal
    (fun j ↦ ⟨(hSpec j).2.2.1, (hSpec j).2.2.2.1⟩)
    (fun j x hx ↦ ((hSpec j).2.2.2.2.2 ⟨x, hx, rfl⟩).2) hInherited
  obtain ⟨W, hW, hCenter, hRelative⟩ := affineFaceMap_relativeCover split center hZero
    Metric.isOpen_ball (Metric.mem_ball_self (half_pos hR))
  refine ⟨W, hW, hCenter, count, post, out, ?_, ?_⟩
  · intro j
    obtain ⟨hc, hd, _, hg, ho, hs, ht, hi⟩ := hPost j
    have hBound : (post j).generalizedDim + (post j).ordinaryDim ≤ n + k := by
      rw [hg, ho]
      exact (hSpec j).2.2.2.2.1.trans_eq hDim
    refine ⟨hc, hd, hs, fun i ↦ ht _ ⟨i, rfl⟩, hBound, fun z hz ↦ ⟨Set.mem_univ _, ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := hi hz
    have hNonneg (i : Fin n) : (0 : ℝ) ≤ (face x).1 i := by
      cases hi : split i with
      | inl j => simpa only [face, affineFaceMap, hi, Sum.elim_inl, Pi.zero_apply] using hx.2 j
      | inr j =>
        have hPos : 0 < positive j x := Set.mem_iInter.mp (hValidAt x (parent.domain_subset hx)).2 j
        simpa only [face, affineFaceMap, hi, Sum.elim_inr, positive] using hPos.le
    change 0 ≤ (parent.eval x).1
    rw [hEval]
    exact hNonneg
  · intro y hy hp
    obtain ⟨x, hx, hxy⟩ := hRelative ⟨hy, hp⟩
    exact hPostCover y ⟨x, ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩, (hEval x).trans hxy⟩

/-- A face recentering pulls an analytic feature germ
back to a centered analytic germ using only the retained exponent rows. -/
private lemma existsPhysicalChartCoverOfAffineFace {n k a r s : ℕ}
    (split : Fin n ≃ Fin r ⊕ Fin s) (center : MixedAxes (Fin n) (Fin k))
    (hZero : ∀ i, center.1 (split.symm (.inl i)) = 0)
    (hPositive : ∀ i, 0 < center.1 (split.symm (.inr i)))
    (hDim : r + (s + k) = n + k)
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (test : MixedAxes (Fin a) (Fin k) → ℝ) (hTest : AnalyticAt ℝ test (monomialFeatureLift powers center))
    (normalize : ∀ (rows : Fin a → Fin r → ℝ), (∀ i j, 0 ≤ rows i j) →
      ∀ g : MixedAxes (Fin a) (Fin (s + k)) → ℝ, AnalyticAt ℝ g (monomialFeatureLift rows 0) →
        HasPhysicalChartCover (g ∘ monomialFeatureLift rows) Set.univ) :
    HasPhysicalChartCoverAt (test ∘ monomialFeatureLift powers) center Set.univ := by
  -- The analytic reader restores the positive-axis monomials and old ordinary coordinates.
  let axes (i : Fin a) := powers i ∘ split.symm
  let rows (i : Fin a) (j : Fin r) := axes i (.inl j)
  let pos (i : Fin s) := center.1 (split.symm (.inr i))
  obtain ⟨read, hAnalytic, hRead⟩ := existsAnalyticFaceFeatureMap
    (fun i : Fin s ↦ i.castAdd k) (fun j : Fin k ↦ j.natAdd s) pos center.2 axes
  have hLift (x : MixedAxes (Fin r) (Fin (s + k))) : read (monomialFeatureLift rows x) =
      monomialFeatureLift powers (affineFaceMap split center x) := by
    refine (hRead x).trans (Prod.ext (funext fun i ↦ ?_) rfl)
    refine Fintype.prod_equiv split.symm _ _ fun j ↦ ?_
    simp only [affineFaceMap, axes, Function.comp_apply, Equiv.apply_symm_apply, pos]
  have hAt : read (monomialFeatureLift rows 0) = monomialFeatureLift powers center :=
    (hLift 0).trans (congrArg (monomialFeatureLift powers) (affineFaceMap_zero split center hZero))
  have hPosZero (i : Fin s) : 0 < pos i + (monomialFeatureLift rows 0).2 (i.castAdd k) := by
    simpa only [monomialFeatureLift, Prod.snd_zero, Pi.zero_apply, add_zero] using hPositive i
  have hPull := hTest.comp_of_eq (hAnalytic _ hPosZero) hAt
  have hCover := normalize rows (fun i j ↦ hPowers i (split.symm (.inl j))) (test ∘ read) hPull
  have hEq : (test ∘ read) ∘ monomialFeatureLift rows = (test ∘ monomialFeatureLift powers) ∘
      affineFaceMap split center := funext fun x ↦ congrArg test (hLift x)
  rw [hEq] at hCover
  exact MixedFeatureChart.existsAffineFaceImageCoreCover split center hZero hPositive hDim _ hCover

/-- At a nonzero generalized coordinate tuple, affine
recentering preserves total dimension and strictly reduces generalized dimension. -/
private lemma existsPhysicalChartCoverOfPositiveFace {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (center : MixedAxes (Fin n) (Fin k)) (hCenter : 0 ≤ center.1) (hPositive : center.1 ≠ 0)
    (test : MixedAxes (Fin a) (Fin k) → ℝ) (hTest : AnalyticAt ℝ test (monomialFeatureLift powers center))
    (normalize : ∀ {r l : ℕ}, r < n → r + l = n + k →
      ∀ (rows : Fin a → Fin r → ℝ), (∀ i j, 0 ≤ rows i j) →
      ∀ g : MixedAxes (Fin a) (Fin l) → ℝ, AnalyticAt ℝ g (monomialFeatureLift rows 0) →
        HasPhysicalChartCover (g ∘ monomialFeatureLift rows) Set.univ) :
    HasPhysicalChartCoverAt (test ∘ monomialFeatureLift powers) center Set.univ := by
  classical
  -- Number the zero coordinates and their complement independently.
  let zeros : Set (Fin n) := {j | center.1 j = 0}
  let retained := Fintype.equivFin zeros
  let promoted := Fintype.equivFin (zerosᶜ : Set (Fin n))
  let split := (Equiv.Set.sumCompl zeros).symm.trans (Equiv.sumCongr retained promoted)
  have hZero (i : Fin (Fintype.card zeros)) : center.1 (split.symm (.inl i)) = 0 :=
    (retained.symm i).property
  have hPos (i : Fin (Fintype.card (zerosᶜ : Set (Fin n)))) :
      0 < center.1 (split.symm (.inr i)) :=
    lt_of_le_of_ne (hCenter _) (Ne.symm (promoted.symm i).property)
  have hCard := Fintype.card_congr split
  simp only [Fintype.card_fin, Fintype.card_sum] at hCard
  have hNonempty : Nonempty (zerosᶜ : Set (Fin n)) := by
    have hSome : ∃ i, center.1 i ≠ 0 := by
      by_contra! hNone
      exact hPositive (funext hNone)
    obtain ⟨i, hi⟩ := hSome
    exact ⟨⟨i, hi⟩⟩
  have hPromoted := Fintype.card_pos_iff.mpr hNonempty
  have hLess : Fintype.card zeros < n := by omega
  have hDim : Fintype.card zeros + (Fintype.card (zerosᶜ : Set (Fin n)) + k) = n + k := by omega
  exact existsPhysicalChartCoverOfAffineFace split center hZero hPos hDim powers hPowers test hTest
    (normalize hLess hDim)

/-- Analytic pullbacks by mixed monomial features
have a local physical cover of no greater total dimension. -/
private lemma hasLocalPhysicalNormalization (dim : ℕ) : HasLocalPhysicalNormalization dim := by
  -- Prove all splittings at a given dimension together: promotion changes the
  -- splitting, whereas removal of a vertical variable decreases the dimension.
  induction dim using Nat.strong_induction_on with
  | h dim hSmaller =>
    have hRegular := existsRegularPhysicalChartCover hSmaller
    intro n
    induction n using Nat.strong_induction_on with
    | h n hAxes =>
      intro k a hDim powers hPowers center hCenter test hTest
      by_cases hUnit : test (monomialFeatureLift powers center) ≠ 0
      · exact existsZeroUnitPhysicalChart powers hPowers test hTest Filter.univ_mem (.inl hUnit)
      by_cases hZero : ∀ᶠ x in 𝓝 center, 0 ≤ x.1 → test (monomialFeatureLift powers x) = 0
      · exact existsZeroUnitPhysicalChart powers hPowers test hTest Filter.univ_mem (.inr hZero)
      -- Promotion uses the inner induction, and only on a strictly smaller axis count.
      have hNormalizeFace {l b : ℕ} (hSize : n + l = dim) (rows : Fin b → Fin n → ℝ)
          (hRows : ∀ i j, 0 ≤ rows i j) (point : MixedAxes (Fin n) (Fin l))
          (hPoint : 0 ≤ point.1) (hPositive : point.1 ≠ 0)
          (read : MixedAxes (Fin b) (Fin l) → ℝ) (hRead : AnalyticAt ℝ read (monomialFeatureLift rows point)) :
          HasPhysicalChartCoverAt (read ∘ monomialFeatureLift rows) point Set.univ :=
        existsPhysicalChartCoverOfPositiveFace rows hRows point hPoint hPositive read hRead
          (fun hLess hRank newRows hNewRows g hg ↦
            hAxes _ hLess (hRank.trans hSize) newRows hNewRows 0 le_rfl g hg)
      by_cases hAxesZero : center.1 = 0
      · -- Read the quotient on compact comparison fibers. The
        -- zero lift uses regular normalization rather than another call at this dimension.
        let split := (Equiv.sumEmpty (Fin n) (Fin 0)).symm
        have hSplitSize : n + (0 + k) = n + k := congrArg (n + ·) (Nat.zero_add k)
        refine existsPhysicalChartCoverOfAffineFace split center (fun i ↦ congrFun hAxesZero _) isEmptyElim
          hSplitSize powers hPowers test hTest ?_
        intro rows hRows read hRead
        by_cases hCenteredZero : ∀ᶠ x in 𝓝 (0 : MixedAxes (Fin n) (Fin (0 + k))),
            0 ≤ x.1 → read (monomialFeatureLift rows x) = 0
        · exact existsZeroUnitPhysicalChart rows hRows read hRead Filter.univ_mem (.inr hCenteredZero)
        have hSize := hSplitSize.trans hDim
        have hRegularHere : ∀ order, HasRegularPhysicalNormalization (n + (0 + k)) order :=
          hSize.symm ▸ hRegular
        exact existsCenteredPhysicalChartCoverOfLeastRows rows hRows read hRead hCenteredZero
          hRegularHere (hNormalizeFace hSize)
      · exact hNormalizeFace hDim powers hPowers center hCenter hAxesZero test hTest

/-- A vanishing but nonzero analytic pullback germ at a
point of the mixed orthant admits a physical normalization there. -/
private lemma existsVanishingPhysicalChartCoverAt {n k a : ℕ}
    (powers : Fin a → Fin n → ℝ) (hPowers : ∀ i j, 0 ≤ powers i j)
    (center : MixedAxes (Fin n) (Fin k)) (hCenter : 0 ≤ center.1)
    (test : MixedAxes (Fin a) (Fin k) → ℝ)
    (hTest : AnalyticAt ℝ test (monomialFeatureLift powers center))
    (hVanish : test (monomialFeatureLift powers center) = 0)
    (hNonzero : ¬ (∀ᶠ x in 𝓝 center, 0 ≤ x.1 → test (monomialFeatureLift powers x) = 0)) :
    HasPhysicalChartCoverAt (test ∘ monomialFeatureLift powers) center Set.univ := by
  -- Specialize the dimension-wise normalizer to the given axes and center.
  exact hasLocalPhysicalNormalization (n + k) rfl powers hPowers center hCenter test hTest

/-- A finite family analytic in mixed monomial features
admits a local finite normalization inside the lifted orthant. -/
lemma exists_local_normalized_mixed_charts {ι κ α : Type*}
    [Fintype ι] [Fintype κ] [Fintype α]
    (powers : α → ι → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    (tests : Finset (MixedAxes α κ → ℝ)) (hTest : ∀ g ∈ tests, AnalyticAt ℝ g 0)
    (hCenter : monomialFeatureLift powers (0 : MixedAxes ι κ) = 0) :
    ∃ V : Set (MixedAxes ι κ), IsOpen V ∧ 0 ∈ V ∧
      ∃ charts : Finset (MixedFeatureChart (MixedAxes α κ)),
      (∀ c ∈ charts, ∀ g ∈ tests, Nonempty (MixedFeatureFactor c g)) ∧
      (∀ c ∈ charts, (c.coordinates ∘ monomialFeatureLift c.powers) ''
        (c.openDomain ∩ {x | 0 ≤ x.1}) ⊆ monomialFeatureLift powers '' {u | 0 ≤ u.1}) ∧
      ∀ u ∈ V, 0 ≤ u.1 → ∃ c ∈ charts, monomialFeatureLift powers u ∈
        (c.coordinates ∘ monomialFeatureLift c.powers) '' (c.openDomain ∩ {x | 0 ≤ x.1}) := by
  classical
  let dim := Fintype.card ι + Fintype.card κ
  -- Refine compact cores, not just images, to retain inherited factors.
  have hScalar : ∀ {n k a : ℕ}, n + k ≤ dim →
      ∀ (p : Fin a → Fin n → ℝ), (∀ i j, 0 ≤ p i j) →
      ∀ (y : MixedAxes (Fin n) (Fin k)), 0 ≤ y.1 →
      ∀ (g : MixedAxes (Fin a) (Fin k) → ℝ), AnalyticAt ℝ g (monomialFeatureLift p y) →
        HasPhysicalChartCoverAt (g ∘ monomialFeatureLift p) y Set.univ := by
    intro n k a _ p hp y hy g hg
    -- A restriction of the identity treats units and germs that vanish on the orthant.
    by_cases hVanish : g (monomialFeatureLift p y) = 0
    · by_cases hZero : ∀ᶠ x in 𝓝 y, 0 ≤ x.1 → g (monomialFeatureLift p x) = 0
      · exact existsZeroUnitPhysicalChart p hp g hg Filter.univ_mem (.inr hZero)
      · exact existsVanishingPhysicalChartCoverAt p hp y hy g hg hVanish hZero
    · exact existsZeroUnitPhysicalChart p hp g hg Filter.univ_mem (.inl hVanish)
  -- Put the initial chart inside the common feature-space neighborhood of analyticity.
  let W := ⋂ g ∈ tests, {z | AnalyticAt ℝ g z}
  have hW : W ∈ 𝓝 (0 : MixedAxes α κ) := by
    apply (Filter.biInter_finset_mem tests).mpr
    intro g hg
    exact (isOpen_analyticAt ℝ g).mem_nhds (hTest g hg)
  have hEmpty (g : MixedAxes α κ → ℝ) (hg : g ∈ (∅ : Finset (MixedAxes α κ → ℝ))) : False :=
    Finset.notMem_empty _ hg
  obtain ⟨V, hV, hV0, parent, core, hCompact, hCore, _, hDim, hImage, hCover⟩ :=
    exists_zero_unit_mixed_chart powers hPowers hW ∅ (fun g hg ↦ (hEmpty g hg).elim)
      hCenter (fun g hg ↦ (hEmpty g hg).elim)
  have hAnalytic (g : MixedAxes α κ → ℝ) (hg : g ∈ tests) (z) (hz : z ∈ parent.eval '' parent.domain) :
      AnalyticAt ℝ g z := (Set.mem_iInter₂.mp (hImage hz).1) g hg
  obtain ⟨count, chart, compactCore, hChart, hRefined⟩ :=
    parent.existsFamilyCoreCoverOfScalarCovers hCompact hCore hDim.le hScalar tests hAnalytic
  -- Project only at the end: core coverage implies domain coverage for the final charts.
  refine ⟨V, hV, hV0, Finset.univ.image chart, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact (hChart j).2.2.1
  · intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact (hChart j).2.2.2.2.trans (hImage.trans Set.inter_subset_right)
  · intro x hx hnonneg
    obtain ⟨j, hj⟩ := hRefined _ (hCover x hx hnonneg)
    refine ⟨chart j, Finset.mem_image_of_mem chart (Finset.mem_univ j), ?_⟩
    exact Set.image_mono (hChart j).2.1 hj

end GeneralizedSemianalytic
