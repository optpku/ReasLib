/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.MonomialFeatures
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Mixed monomial feature charts

A `MixedFeatureChart` maps a relatively open subset of a mixed orthant through
finitely many real-power monomials and an analytic map on the resulting features
and ordinary coordinates. A `MixedFeatureFactor` expresses a test on the chart
as zero or as a monomial times an analytic unit that is nonvanishing on the
compact enclosure.

The composition results pull back monomial features through normalized
generalized coordinates and combine their exponents by weighted sums. They
transport factorizations and compact image covers through chart composition.
For a finite family of analytic tests whose pullbacks are zero germs or whose
values at the origin are nonzero, a single restricted chart realizes the
corresponding factorizations.
-/

public section

open scoped BigOperators Topology

namespace GeneralizedSemianalytic

/-- A mixed parameter space has generalized axes `ι`
and ordinary axes `κ`. -/
abbrev MixedAxes (ι κ : Type*) := (ι → ℝ) × (κ → ℝ)

/-- The mixed lift is continuous for nonnegative exponents. -/
lemma continuous_monomialFeatureLift {ι κ α : Type*} [Fintype ι]
    {powers : α → ι → ℝ} (hPowers : ∀ a j, 0 ≤ powers a j) :
    Continuous (monomialFeatureLift (κ := κ) powers) := by
  -- Each feature is a finite product of continuous coordinate powers.
  exact (continuous_pi fun a ↦ continuous_finsetProd _ fun j _ ↦
    (Real.continuous_rpow_const (hPowers a j)).comp
      ((continuous_apply j).comp continuous_fst)).prodMk continuous_snd

/-- A single-coordinate exponent vector reads a power of
that coordinate from the monomial lift. -/
lemma monomialFeatureLift_axis {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (u : MixedAxes ι κ) (i : ι) :
    (monomialFeatureLift (fun a j ↦ if j = a then q a else 0) u).1 i = u.1 i ^ q i := by
  -- Only the selected coordinate can contribute a nontrivial factor.
  simp [monomialFeatureLift, Finset.prod_ite_eq']

/-- A mixed chart has a relative-open orthant domain, a
compact enclosure, and a coordinate map on independent monomial features. -/
structure MixedFeatureChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  generalizedDim : ℕ
  ordinaryDim : ℕ
  featureCount : ℕ
  powers : Fin featureCount → Fin generalizedDim → ℝ
  powers_nonneg : ∀ a j, 0 ≤ powers a j
  openDomain : Set (MixedAxes (Fin generalizedDim) (Fin ordinaryDim))
  isOpen_openDomain : IsOpen openDomain
  enclosure : Set (MixedAxes (Fin generalizedDim) (Fin ordinaryDim))
  isCompact_enclosure : IsCompact enclosure
  enclosure_nonneg : ∀ x ∈ enclosure, 0 ≤ x.1
  domain_subset : openDomain ∩ {x | 0 ≤ x.1} ⊆ enclosure
  featureOpen : Set (MixedAxes (Fin featureCount) (Fin ordinaryDim))
  isOpen_featureOpen : IsOpen featureOpen
  mapsTo_featureOpen : Set.MapsTo (monomialFeatureLift powers) enclosure featureOpen
  coordinates : MixedAxes (Fin featureCount) (Fin ordinaryDim) → E
  analytic_coordinates : AnalyticOnNhd ℝ coordinates featureOpen

/-- A scalar test on a mixed chart is either zero or a
monomial times a nonvanishing analytic unit in the chart's independent features. -/
structure MixedFeatureFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : MixedFeatureChart E) (test : E → ℝ) where
  isZero : Bool
  exponent : Fin c.generalizedDim → ℝ
  exponent_nonneg : ∀ j, 0 ≤ exponent j
  unit : MixedAxes (Fin c.featureCount) (Fin c.ordinaryDim) → ℝ
  analytic_unit : AnalyticOnNhd ℝ unit c.featureOpen
  unit_ne : ∀ x ∈ c.enclosure, unit (monomialFeatureLift c.powers x) ≠ 0
  factor_eq : ∀ x ∈ c.openDomain ∩ {y | 0 ≤ y.1},
    test (c.coordinates (monomialFeatureLift c.powers x)) = if isZero then 0 else
      unit (monomialFeatureLift c.powers x) * ∏ j, x.1 j ^ exponent j

@[expose] public section

namespace MixedFeatureChart

/-- The physical domain of a mixed chart is the
intersection of its ambient open domain with the closed mixed orthant. -/
def domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : MixedFeatureChart E) : Set (MixedAxes (Fin chart.generalizedDim)
      (Fin chart.ordinaryDim)) := chart.openDomain ∩ {x | 0 ≤ x.1}

noncomputable section

/-- A mixed chart is evaluated by first taking its
monomial features, then applying its coordinate map. -/
def eval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (chart : MixedFeatureChart E) :
    MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim) → E :=
  chart.coordinates ∘ monomialFeatureLift chart.powers

end

end MixedFeatureChart

end

/-- Membership in the physical domain requires membership in the chart's
open set and nonnegative generalized coordinates. -/
lemma MixedFeatureChart.mem_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : MixedFeatureChart E) (x : MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim)) :
    x ∈ chart.domain ↔ x ∈ chart.openDomain ∧ 0 ≤ x.1 := Iff.rfl

/-- Chart evaluation is the analytic coordinate map applied to the monomial features. -/
lemma MixedFeatureChart.eval_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : MixedFeatureChart E) (x : MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim)) :
    chart.eval x = chart.coordinates (monomialFeatureLift chart.powers x) := rfl

@[expose] public section

namespace MixedFeatureFactor

noncomputable section

/-- The analytic unit of a factor evaluated on the physical coordinates of its chart. -/
def evalUnit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {chart : MixedFeatureChart E} {test : E → ℝ}
    (factor : MixedFeatureFactor chart test) (x : MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim)) :
    ℝ := factor.unit (monomialFeatureLift chart.powers x)

end

end MixedFeatureFactor

end

/-- The evaluated unit is nonzero throughout the chart's compact enclosure. -/
lemma MixedFeatureFactor.evalUnit_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {chart : MixedFeatureChart E} {test : E → ℝ}
    (factor : MixedFeatureFactor chart test) {x : MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim)}
    (hx : x ∈ chart.enclosure) : factor.evalUnit x ≠ 0 := factor.unit_ne x hx

/-- A factor evaluates to zero on the zero branch and to its evaluated unit
times its monomial on the other branch. -/
lemma MixedFeatureFactor.eval_factor_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {chart : MixedFeatureChart E} {test : E → ℝ} (factor : MixedFeatureFactor chart test)
    {x : MixedAxes (Fin chart.generalizedDim) (Fin chart.ordinaryDim)} (hx : x ∈ chart.domain) :
    test (chart.eval x) = if factor.isZero then 0 else
      factor.evalUnit x * ∏ j, x.1 j ^ factor.exponent j := factor.factor_eq x hx

/-- Mixed chart evaluation is continuous on the
preimage of its analytic feature neighborhood. -/
lemma MixedFeatureChart.continuousOn_eval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (chart : MixedFeatureChart E) :
    ContinuousOn chart.eval (monomialFeatureLift chart.powers ⁻¹' chart.featureOpen) := by
  -- The level of independent features is where analyticity gives continuity.
  exact chart.analytic_coordinates.continuousOn.comp
    (continuous_monomialFeatureLift chart.powers_nonneg).continuousOn
    (Set.mapsTo_preimage _ _)

/-- Restricting a child chart to a parent's physical
domain gives a relatively open domain with a compact closure mapped into the
parent's enclosure, provided the child already maps into the parent orthant. -/
private lemma MixedFeatureChart.existsCompDomain {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    (child : MixedFeatureChart (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)))
    (hOrthant : ∀ x ∈ child.domain, 0 ≤ (child.eval x).1) :
    ∃ O : Set (MixedAxes (Fin child.generalizedDim) (Fin child.ordinaryDim)), IsOpen O ∧
      O ∩ {x | 0 ≤ x.1} = child.domain ∩ child.eval ⁻¹' parent.domain ∧
      IsCompact (closure (O ∩ {x | 0 ≤ x.1})) ∧
      closure (O ∩ {x | 0 ≤ x.1}) ⊆ child.enclosure ∧
      Set.MapsTo child.eval (closure (O ∩ {x | 0 ≤ x.1})) parent.enclosure := by
  -- Only the parent's open condition is pulled back when restricting the domain.
  let W := monomialFeatureLift child.powers ⁻¹' child.featureOpen
  let O := child.openDomain ∩ (W ∩ child.eval ⁻¹' parent.openDomain)
  have hW : IsOpen W := child.isOpen_featureOpen.preimage
    (continuous_monomialFeatureLift child.powers_nonneg)
  have hOW : IsOpen O := child.isOpen_openDomain.inter
    (child.continuousOn_eval.isOpen_inter_preimage hW parent.isOpen_openDomain)
  have hDomain : O ∩ {x | 0 ≤ x.1} = child.domain ∩ child.eval ⁻¹' parent.domain := by
    ext x
    constructor
    · intro hx
      have hChild : x ∈ child.domain := ⟨hx.1.1, hx.2⟩
      exact ⟨hChild, hx.1.2.2, hOrthant x hChild⟩
    · intro hx
      exact ⟨⟨hx.1.1, child.mapsTo_featureOpen (child.domain_subset hx.1), hx.2.1⟩, hx.1.2⟩
  -- Closed enclosures control the boundary added by taking the closure.
  have hClosed : IsClosed (child.enclosure ∩ child.eval ⁻¹' parent.enclosure) :=
    (child.continuousOn_eval.mono child.mapsTo_featureOpen).preimage_isClosed_of_isClosed
      child.isCompact_enclosure.isClosed parent.isCompact_enclosure.isClosed
  have hClosure : closure (O ∩ {x | 0 ≤ x.1}) ⊆
      child.enclosure ∩ child.eval ⁻¹' parent.enclosure :=
    closure_minimal (fun _ hx ↦
      ⟨child.domain_subset (hDomain ▸ hx).1, parent.domain_subset (hDomain ▸ hx).2⟩) hClosed
  have hSub := hClosure.trans Set.inter_subset_left
  exact ⟨O, hOW, hDomain, child.isCompact_enclosure.of_isClosed_subset isClosed_closure hSub,
    hSub, fun _ hx ↦ (hClosure hx).2⟩

/-- A nonvanishing real analytic function has analytic
absolute value at the given point. -/
private lemma analyticAtAbsOfNonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z : E} (hg : AnalyticAt ℝ g z) (hne : g z ≠ 0) :
    AnalyticAt ℝ (fun x ↦ |g x|) z := by
  -- The sign is constant in a neighborhood, so only `g` or `-g` is needed there.
  rcases lt_or_gt_of_ne hne with hn | hp
  · refine hg.neg.congr ?_
    filter_upwards [hg.continuousAt (Iio_mem_nhds hn)] with x hx
    exact (abs_of_neg hx).symm
  · refine hg.congr ?_
    filter_upwards [hg.continuousAt (Ioi_mem_nhds hp)] with x hx
    exact (abs_of_pos hx).symm

/-- Substitution into a monomial either kills the row on
a pinned coordinate or sums the weighted exponents in each input coordinate. -/
lemma monomialFeatureLift_comp {ι η : Type*} [Fintype ι] [Fintype η]
    (pinned : η → Bool) {x : ι → ℝ} (hx : 0 ≤ x) {e : η → ι → ℝ}
    (he : ∀ i, 0 ≤ e i) {w : η → ℝ} (hw : 0 ≤ w) {unit : η → ℝ} (hu : 0 ≤ unit) :
    (∏ i, (if pinned i then 0 else unit i * ∏ j, x j ^ e i j) ^ w i) =
      if ∃ i, pinned i = true ∧ w i ≠ 0 then 0 else
        (∏ i, unit i ^ w i) * ∏ j, x j ^ (∑ i, e i j * w i) := by
  classical
  by_cases hKill : ∃ i, pinned i = true ∧ w i ≠ 0
  · -- A nonzero weight on a pinned coordinate contributes a zero factor.
    rw [ite_eq_left hKill]
    obtain ⟨i, hi, hwi⟩ := hKill
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [hi, ite_true, Real.zero_rpow hwi]
  · -- All pinned coordinates have weight zero, so their units can be included.
    rw [ite_eq_right hKill]
    calc
      _ = ∏ i, unit i ^ w i * ∏ j, x j ^ (e i j * w i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : pinned i = true
        · have hz : w i = 0 := not_ne_iff.mp fun h ↦ hKill ⟨i, hi, h⟩
          simp only [hz, Real.rpow_zero, mul_zero, Finset.prod_const_one, mul_one]
        · rw [ite_eq_right hi,
            Real.mul_rpow (hu i) (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j) _),
            ← Real.finsetProd_rpow _ _ (fun j _ ↦ Real.rpow_nonneg (hx j) _)]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_mul (hx j) _ _).symm
      _ = (∏ i, unit i ^ w i) * ∏ j, ∏ i, x j ^ (e i j * w i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun i j ↦ x j ^ (e i j * w i))]
      _ = _ := congrArg ((∏ i, unit i ^ w i) * ·) (Finset.prod_congr rfl fun j _ ↦
        (Real.rpow_sum_of_nonneg (hx j) fun i _ ↦ mul_nonneg (he i j) (hw i)).symm)

/-- A nonnegative generalized output with a mixed
factorization can be written using the absolute unit, also on the closure of
the part of the chart where the output is nonnegative. -/
private lemma MixedFeatureFactor.eqAbsOnClosure {ι κ : Type*} [Fintype ι] [Fintype κ]
    {chart : MixedFeatureChart (MixedAxes ι κ)} {D : Set (MixedAxes (Fin chart.generalizedDim)
      (Fin chart.ordinaryDim))} (hD : D ⊆ chart.domain) (i : ι)
    (factor : MixedFeatureFactor chart (fun z ↦ z.1 i))
    (hnonneg : ∀ x ∈ D, 0 ≤ (chart.eval x).1 i) :
    ∀ x ∈ closure D, (chart.eval x).1 i = if factor.isZero then 0 else
      |factor.unit (monomialFeatureLift chart.powers x)| * ∏ j, x.1 j ^ factor.exponent j := by
  let eval := fun x ↦ (chart.eval x).1 i
  let rhs := fun x ↦ if factor.isZero then 0 else
    |factor.unit (monomialFeatureLift chart.powers x)| * ∏ j, x.1 j ^ factor.exponent j
  have hLift := continuous_monomialFeatureLift (κ := Fin chart.ordinaryDim) chart.powers_nonneg
  have hEval : ContinuousOn eval chart.enclosure :=
    (continuous_apply i).comp_continuousOn
      (continuous_fst.comp_continuousOn (chart.continuousOn_eval.mono chart.mapsTo_featureOpen))
  have hRhs : ContinuousOn rhs chart.enclosure := by
    by_cases h : factor.isZero = true
    · simp only [rhs, ite_eq_left h]
      exact continuousOn_const
    · simp only [rhs, ite_eq_right h]
      exact ((factor.analytic_unit.continuousOn.comp hLift.continuousOn chart.mapsTo_featureOpen).abs).mul
        (continuous_finsetProd _ fun j _ ↦ (Real.continuous_rpow_const (factor.exponent_nonneg j)).comp
          ((continuous_apply j).comp continuous_fst)).continuousOn
  -- The two formulas agree on `D`, hence on its closure in the closed enclosure.
  have hClosed : IsClosed (chart.enclosure ∩ (eval - rhs) ⁻¹' {0}) :=
    (hEval.sub hRhs).preimage_isClosed_of_isClosed chart.isCompact_enclosure.isClosed
      isClosed_singleton
  have hSub : D ⊆ chart.enclosure ∩ (eval - rhs) ⁻¹' {0} := by
    intro x hx
    refine ⟨chart.domain_subset (hD hx), ?_⟩
    suffices heq : eval x = rhs x from sub_eq_zero.mpr heq
    have heq := congrArg abs (factor.factor_eq x (hD hx))
    have hAbs : |(chart.coordinates (monomialFeatureLift chart.powers x)).1 i| = eval x :=
      abs_of_nonneg (hnonneg x hx)
    by_cases h : factor.isZero = true
    · simpa only [rhs, eval, hAbs, ite_eq_left h, abs_zero] using heq
    · have hProd : 0 ≤ ∏ j, x.1 j ^ factor.exponent j :=
        Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg ((hD hx).2 j) _
      simpa only [rhs, eval, hAbs, ite_eq_right h, abs_mul, abs_of_nonneg hProd] using heq
  exact fun x hx ↦ sub_eq_zero.mp ((closure_minimal hSub hClosed hx).2)

/-- A feature projection from a mixed feature space is analytic. -/
lemma analyticAt_mixedFeatureProjection {α κ : Type*} [Fintype α] [Fintype κ]
    (a : α) (z : MixedAxes α κ) : AnalyticAt ℝ (fun v : MixedAxes α κ ↦ v.1 a) z := by
  -- The projection is the composition of two continuous linear maps.
  exact (ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ).analyticAt _ |>.comp analyticAt_fst

/-- Pulling back a parent's independent features through
a child with normalized generalized outputs gives one analytic substitution.
On the restricted enclosure the same positive units compute every pulled-back
monomial, including rows not in the parent's feature family. -/
private lemma MixedFeatureChart.existsPullbackFeatureLift {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    (child : MixedFeatureChart (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)))
    (factors : ∀ i : Fin parent.generalizedDim, MixedFeatureFactor child (fun z ↦ z.1 i))
    {D : Set (MixedAxes (Fin child.generalizedDim) (Fin child.ordinaryDim))}
    (hD : D ⊆ child.domain) (hMaps : Set.MapsTo child.eval D parent.domain)
    (hClosure : Set.MapsTo child.eval (closure D) parent.enclosure) :
    ∃ (n : ℕ) (powers : Fin n → Fin child.generalizedDim → ℝ)
      (W : Set (MixedAxes (Fin n) (Fin child.ordinaryDim)))
      (Q : MixedAxes (Fin n) (Fin child.ordinaryDim) →
        MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim))
      (forget : MixedAxes (Fin n) (Fin child.ordinaryDim) →
        MixedAxes (Fin child.featureCount) (Fin child.ordinaryDim))
      (units : (Fin parent.generalizedDim → ℝ) → MixedAxes (Fin n) (Fin child.ordinaryDim) → ℝ),
      (∀ a j, 0 ≤ powers a j) ∧ IsOpen W ∧ Set.MapsTo (monomialFeatureLift powers) (closure D) W ∧
      Set.MapsTo Q W parent.featureOpen ∧ AnalyticOnNhd ℝ Q W ∧
      Set.MapsTo forget W child.featureOpen ∧ AnalyticOnNhd ℝ forget W ∧
      (∀ x, forget (monomialFeatureLift powers x) = monomialFeatureLift child.powers x) ∧
      (∀ w, AnalyticOnNhd ℝ (units w) W) ∧
      (∀ x ∈ closure D, Q (monomialFeatureLift powers x) =
        monomialFeatureLift parent.powers (child.eval x)) ∧
      ∀ x ∈ closure D, ∀ w : Fin parent.generalizedDim → ℝ, 0 ≤ w →
        0 < units w (monomialFeatureLift powers x) ∧
        (∏ i, (child.eval x).1 i ^ w i) =
          if ∃ i, (factors i).isZero = true ∧ w i ≠ 0 then 0 else
            units w (monomialFeatureLift powers x) *
              ∏ j, x.1 j ^ (∑ i, (factors i).exponent j * w i) := by
  classical
  let A := Fin child.featureCount ⊕ Fin parent.featureCount
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let exponent (w : Fin parent.generalizedDim → ℝ) (j : Fin child.generalizedDim) :=
    ∑ i, (factors i).exponent j * w i
  have hExponent (w : Fin parent.generalizedDim → ℝ) (hw : 0 ≤ w) (j : Fin child.generalizedDim) :
      0 ≤ exponent w j := Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((factors i).exponent_nonneg j) (hw i)
  -- Adjoin only the rows needed by the parent feature map.
  let powers := fun a : Fin (Fintype.card A) ↦
    Sum.elim child.powers (fun b ↦ exponent (parent.powers b)) (e.symm a)
  have hPowers (a j) : 0 ≤ powers a j := by
    dsimp only [powers]
    cases e.symm a with
    | inl b => exact child.powers_nonneg b j
    | inr b => exact hExponent _ (parent.powers_nonneg b) j
  let forget : MixedAxes (Fin (Fintype.card A)) (Fin child.ordinaryDim) →
      MixedAxes (Fin child.featureCount) (Fin child.ordinaryDim) :=
    fun z ↦ (fun a ↦ z.1 (e (.inl a)), z.2)
  have hForgetAt (z) : AnalyticAt ℝ forget z :=
    (AnalyticAt.pi fun a ↦ analyticAt_mixedFeatureProjection (e (.inl a)) z).prod analyticAt_snd
  have hForget (x : MixedAxes (Fin child.generalizedDim) (Fin child.ordinaryDim)) :
      forget (monomialFeatureLift powers x) = monomialFeatureLift child.powers x := by
    refine Prod.ext (funext fun a ↦ ?_) rfl
    simp only [forget, monomialFeatureLift, powers, e.symm_apply_apply, Sum.elim_inl]
  let U := forget ⁻¹' child.featureOpen
  have hU : IsOpen U := child.isOpen_featureOpen.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (hForgetAt z).continuousAt)
  let rawUnit (i : Fin parent.generalizedDim) := (factors i).unit ∘ forget
  have hRaw (i : Fin parent.generalizedDim) : AnalyticOnNhd ℝ (rawUnit i) U :=
    fun z hz ↦ ((factors i).analytic_unit _ hz).comp (hForgetAt z)
  let P := U ∩ ⋂ i, U ∩ (rawUnit i) ⁻¹' {t | t ≠ 0}
  have hP : IsOpen P := hU.inter (isOpen_iInter_of_finite fun i ↦
    (hRaw i).continuousOn.isOpen_inter_preimage hU isOpen_ne)
  let units (w : Fin parent.generalizedDim → ℝ) (z) := ∏ i, |rawUnit i z| ^ w i
  have hPositive (z) (hz : z ∈ P) (i : Fin parent.generalizedDim) : 0 < |rawUnit i z| :=
    abs_pos.mpr ((Set.mem_iInter.mp hz.2 i).2)
  have hUnits (w) : AnalyticOnNhd ℝ (units w) P := by
    intro z hz
    exact Finset.analyticAt_fun_prod _ fun i _ ↦ AnalyticAt.rpow_const_of_pos
      (analyticAtAbsOfNonzero (hRaw i z hz.1) (abs_pos.mp (hPositive z hz i))) (hPositive z hz i) _
  -- The open positive-unit locus contains every actual feature of the closure.
  have hChildK : closure D ⊆ child.enclosure :=
    closure_minimal (hD.trans child.domain_subset) child.isCompact_enclosure.isClosed
  have hLiftP : Set.MapsTo (monomialFeatureLift powers) (closure D) P := by
    intro x hx
    have hFeat : forget (monomialFeatureLift powers x) ∈ child.featureOpen :=
      (hForget x).symm ▸ child.mapsTo_featureOpen (hChildK hx)
    refine ⟨hFeat, Set.mem_iInter.mpr fun i ↦ ⟨hFeat, ?_⟩⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, rawUnit, Function.comp_apply, hForget] using
      (factors i).unit_ne x (hChildK hx)
  have hRow (x) (hx : x ∈ closure D) (w : Fin parent.generalizedDim → ℝ) (hw : 0 ≤ w) :
      (∏ i, (child.eval x).1 i ^ w i) =
        if ∃ i, (factors i).isZero = true ∧ w i ≠ 0 then 0 else
          units w (monomialFeatureLift powers x) * ∏ j, x.1 j ^ exponent w j := by
    have hCoord (i) : (child.eval x).1 i = if (factors i).isZero then 0 else
        |rawUnit i (monomialFeatureLift powers x)| * ∏ j, x.1 j ^ (factors i).exponent j := by
      simpa only [rawUnit, Function.comp_apply, hForget] using
        MixedFeatureFactor.eqAbsOnClosure hD i (factors i) (fun y hy ↦ (hMaps hy).2 i) x hx
    have hUnit (i) : 0 ≤ |rawUnit i (monomialFeatureLift powers x)| := abs_nonneg _
    calc
      _ = (∏ i, (if (factors i).isZero then 0 else
          |rawUnit i (monomialFeatureLift powers x)| * ∏ j, x.1 j ^ (factors i).exponent j) ^ w i) :=
        Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ w i) (hCoord i)
      _ = _ := by
        have hSubst := monomialFeatureLift_comp (fun i ↦ (factors i).isZero)
          (child.enclosure_nonneg x (hChildK hx)) (fun i ↦ (factors i).exponent_nonneg) hw hUnit
        by_cases hk : ∃ i, (factors i).isZero = true ∧ w i ≠ 0
        · simpa only [ite_eq_left hk] using hSubst
        · simpa only [ite_eq_right hk, units, exponent] using hSubst
  let row (b : Fin parent.featureCount) (z : MixedAxes (Fin (Fintype.card A))
      (Fin child.ordinaryDim)) :=
    if ∃ i, (factors i).isZero = true ∧ parent.powers b i ≠ 0 then 0 else
      units (parent.powers b) z * z.1 (e (.inr b))
  let Q : MixedAxes (Fin (Fintype.card A)) (Fin child.ordinaryDim) →
      MixedAxes (Fin parent.featureCount) (Fin parent.ordinaryDim) :=
    fun z ↦ (fun b ↦ row b z, (child.coordinates (forget z)).2)
  have hRowAnalytic (b : Fin parent.featureCount) (z) (hz : z ∈ P) : AnalyticAt ℝ (row b) z := by
    by_cases hk : ∃ i, (factors i).isZero = true ∧ parent.powers b i ≠ 0
    · simp only [row, ite_eq_left hk]
      exact analyticAt_const
    · simp only [row, ite_eq_right hk]
      exact (hUnits _ z hz).mul (analyticAt_mixedFeatureProjection (e (.inr b)) z)
  have hQ : AnalyticOnNhd ℝ Q P := by
    intro z hz
    exact (AnalyticAt.pi fun b ↦ hRowAnalytic b z hz).prod
      (analyticAt_snd.comp ((child.analytic_coordinates _ hz.1).comp (hForgetAt z)))
  -- This square is the only evaluation rule required by the parent chart.
  have hEval (x) (hx : x ∈ closure D) : Q (monomialFeatureLift powers x) =
      monomialFeatureLift parent.powers (child.eval x) := by
    refine Prod.ext (funext fun b ↦ ?_) ?_
    · simpa only [Q, row, monomialFeatureLift, powers, e.symm_apply_apply, Sum.elim_inr] using
        (hRow x hx (parent.powers b) (parent.powers_nonneg b)).symm
    · exact congrArg (fun z ↦ (child.coordinates z).2) (hForget x)
  let W := P ∩ Q ⁻¹' parent.featureOpen
  refine ⟨_, powers, W, Q, forget, units, hPowers,
    hQ.continuousOn.isOpen_inter_preimage hP parent.isOpen_featureOpen, ?_,
    fun _ hz ↦ hz.2, hQ.mono Set.inter_subset_left, fun _ hz ↦ hz.1.1,
    fun z _ ↦ hForgetAt z, hForget,
    fun w ↦ (hUnits w).mono Set.inter_subset_left, hEval, ?_⟩
  · intro x hx
    have hParent : Q (monomialFeatureLift powers x) ∈ parent.featureOpen :=
      (hEval x hx).symm ▸ parent.mapsTo_featureOpen (hClosure hx)
    exact ⟨hLiftP hx, hParent⟩
  · intro x hx w hw
    exact ⟨Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hPositive _ (hLiftP hx) i) _, hRow x hx w hw⟩

/-- A product of two zero-or-monomial formulas is again
a zero-or-monomial formula, with exponents added and units multiplied. -/
private lemma MixedFeatureFactor.existsOfProductFormula {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {chart : MixedFeatureChart E} {test : E → ℝ}
    (pinned₁ pinned₂ : Bool) {e₁ e₂ : Fin chart.generalizedDim → ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    {unit₁ unit₂ : MixedAxes (Fin chart.featureCount) (Fin chart.ordinaryDim) → ℝ}
    (ha₁ : AnalyticOnNhd ℝ unit₁ chart.featureOpen)
    (ha₂ : AnalyticOnNhd ℝ unit₂ chart.featureOpen)
    (hn₁ : ∀ x ∈ chart.enclosure, unit₁ (monomialFeatureLift chart.powers x) ≠ 0)
    (hn₂ : ∀ x ∈ chart.enclosure, unit₂ (monomialFeatureLift chart.powers x) ≠ 0)
    (heq : ∀ x ∈ chart.domain, test (chart.eval x) =
      (if pinned₁ then 0 else unit₁ (monomialFeatureLift chart.powers x) * ∏ j, x.1 j ^ e₁ j) *
      (if pinned₂ then 0 else unit₂ (monomialFeatureLift chart.powers x) * ∏ j, x.1 j ^ e₂ j)) :
    Nonempty (MixedFeatureFactor chart test) := by
  -- Multiply units on the entire feature neighborhood before using the domain formula.
  refine ⟨{
    isZero := pinned₁ || pinned₂
    exponent := fun j ↦ e₁ j + e₂ j
    exponent_nonneg := fun j ↦ add_nonneg (he₁ j) (he₂ j)
    unit := fun z ↦ unit₁ z * unit₂ z
    analytic_unit := fun z hz ↦ (ha₁ z hz).mul (ha₂ z hz)
    unit_ne := fun x hx ↦ mul_ne_zero (hn₁ x hx) (hn₂ x hx)
    factor_eq := ?_ }⟩
  intro x hx
  have hProd : (∏ j, x.1 j ^ (e₁ j + e₂ j)) = (∏ j, x.1 j ^ e₁ j) * ∏ j, x.1 j ^ e₂ j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_add_of_nonneg (hx.2 j) (he₁ j) (he₂ j)
  -- Pinned factors give zero; otherwise the monomial product adds exponents.
  refine (heq x hx).trans ?_
  cases pinned₁
  all_goals cases pinned₂
  all_goals simp only [Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true,
    zero_mul, mul_zero, hProd, mul_mul_mul_comm]

/-- A chart with normalized generalized outputs can be
composed with a parent chart on the preimage of its domain. The composition has
the child's physical dimensions and exact restricted image, preserves parent factorizations, and transports
normalized child residuals after multiplication by a parent monomial. A compact subset in the restricted
child domain also gives a compact subset with the same image in the composite. -/
private lemma MixedFeatureChart.existsPullbackChartWithDims {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    (child : MixedFeatureChart (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)))
    (factors : ∀ i : Fin parent.generalizedDim, MixedFeatureFactor child (fun z ↦ z.1 i))
    (hOrthant : ∀ x ∈ child.domain, 0 ≤ (child.eval x).1) :
    ∃ C : MixedFeatureChart E,
      C.generalizedDim = child.generalizedDim ∧ C.ordinaryDim = child.ordinaryDim ∧
      C.eval '' C.domain = parent.eval '' (child.eval '' (child.domain ∩ child.eval ⁻¹' parent.domain)) ∧
      (∀ K, IsCompact K → K ⊆ child.domain ∩ child.eval ⁻¹' parent.domain →
        ∃ L, IsCompact L ∧ L ⊆ C.domain ∧ C.eval '' L = parent.eval '' (child.eval '' K)) ∧
      (∀ test : E → ℝ, MixedFeatureFactor parent test → Nonempty (MixedFeatureFactor C test)) ∧
      ∀ (test : E → ℝ) (residual : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) → ℝ)
        (weight : Fin parent.generalizedDim → ℝ), 0 ≤ weight → MixedFeatureFactor child residual →
        (∀ y ∈ parent.domain, test (parent.eval y) = residual y * ∏ i, y.1 i ^ weight i) →
        Nonempty (MixedFeatureFactor C test) := by
  classical
  -- Restrict in physical space, then use one analytic substitution for all parent data.
  obtain ⟨O, hO, hDom, hCompact, hSub, hEnc⟩ := parent.existsCompDomain child hOrthant
  let D : Set (MixedAxes (Fin child.generalizedDim) (Fin child.ordinaryDim)) := O ∩ {x | 0 ≤ x.1}
  have hDEq : D = child.domain ∩ child.eval ⁻¹' parent.domain := hDom
  have hChild : D ⊆ child.domain := fun _ hx ↦ (hDEq ▸ hx).1
  have hParent : Set.MapsTo child.eval D parent.domain := fun _ hx ↦ (hDEq ▸ hx).2
  obtain ⟨n, powers, W, Q, forget, units, hp, hW, hLift, hQW, hQ, hForgetW, hForgetA,
    hForget, hUnits, hEval, hRow⟩ :=
    parent.existsPullbackFeatureLift child factors hChild hParent hEnc
  have hCoord : AnalyticOnNhd ℝ (parent.coordinates ∘ Q) W :=
    fun z hz ↦ (parent.analytic_coordinates _ (hQW hz)).comp (hQ z hz)
  let C : MixedFeatureChart E :=
    { generalizedDim := child.generalizedDim
      ordinaryDim := child.ordinaryDim
      featureCount := n
      powers := powers
      powers_nonneg := hp
      openDomain := O
      isOpen_openDomain := hO
      enclosure := closure D
      isCompact_enclosure := hCompact
      enclosure_nonneg := fun x hx ↦ child.enclosure_nonneg x (hSub hx)
      domain_subset := subset_closure
      featureOpen := W
      isOpen_featureOpen := hW
      mapsTo_featureOpen := hLift
      coordinates := parent.coordinates ∘ Q
      analytic_coordinates := hCoord }
  have hC (x) (hx : x ∈ closure D) : C.eval x = parent.eval (child.eval x) :=
    congrArg parent.coordinates (hEval x hx)
  refine ⟨C, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · -- The domain equality and the substitution square preserve the whole image.
    have hImage : C.eval '' D = (parent.eval ∘ child.eval) '' D :=
      Set.image_congr fun x hx ↦ hC x (subset_closure hx)
    calc
      C.eval '' C.domain = C.eval '' D := rfl
      _ = (parent.eval ∘ child.eval) '' D := hImage
      _ = parent.eval '' (child.eval '' D) := (Set.image_image parent.eval child.eval D).symm
      _ = _ := by rw [hDEq]
  · -- The same physical points lie in the restricted domain of the composite.
    intro K hK hSubK
    have hKD : K ⊆ D := hDEq.symm ▸ hSubK
    refine ⟨K, hK, hKD, ?_⟩
    rw [Set.image_image]
    exact Set.image_congr fun x hx ↦ hC x (subset_closure (hKD hx))
  · -- A surviving parent monomial picks up the product of the child units.
    intro test f
    let kill := ∃ i, (factors i).isZero = true ∧ f.exponent i ≠ 0
    let u := fun z ↦ f.unit (Q z) * units f.exponent z
    have ha : AnalyticOnNhd ℝ u W := fun z hz ↦
      ((f.analytic_unit _ (hQW hz)).comp (hQ z hz)).mul (hUnits _ z hz)
    have hn (x) (hx : x ∈ closure D) : u (monomialFeatureLift powers x) ≠ 0 := by
      have hNe : f.unit (Q (monomialFeatureLift powers x)) ≠ 0 := by
        rw [hEval x hx]
        exact f.unit_ne _ (hEnc hx)
      exact mul_ne_zero hNe (ne_of_gt (hRow x hx f.exponent f.exponent_nonneg).1)
    refine ⟨{
      isZero := if kill then true else f.isZero
      exponent := fun j ↦ ∑ i, (factors i).exponent j * f.exponent i
      exponent_nonneg := fun j ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg ((factors i).exponent_nonneg j) (f.exponent_nonneg i)
      unit := u
      analytic_unit := ha
      unit_ne := hn
      factor_eq := ?_ }⟩
    intro x hx
    have hxD : x ∈ D := hx
    have hxK := subset_closure hxD
    have hTest : test (parent.eval (child.eval x)) = if f.isZero then 0 else
        f.unit (monomialFeatureLift parent.powers (child.eval x)) *
          ∏ i, (child.eval x).1 i ^ f.exponent i := f.factor_eq _ (hParent hxD)
    have hLeft : test (C.eval x) = _ := (congrArg test (hC x hxK)).trans hTest
    have hProduct := (hRow x hxK f.exponent f.exponent_nonneg).2
    suffices h : test (C.eval x) = if (if kill then true else f.isZero) then 0 else
        u (monomialFeatureLift powers x) * ∏ j, x.1 j ^ (∑ i, (factors i).exponent j * f.exponent i)
      from h
    calc
      _ = _ := hLeft
      _ = _ := by
        rw [← hEval x hxK, hProduct]
        by_cases hk : kill
        · simp only [kill] at hk
          simp only [hk, ite_true, mul_zero, ite_self, kill]
        · have hnk : ¬ ∃ i, (factors i).isZero = true ∧ f.exponent i ≠ 0 := hk
          by_cases fzero : f.isZero = true
          · simp only [ite_eq_right hk, ite_eq_left fzero]
          · simp only [ite_eq_right hk, ite_eq_right hnk, ite_eq_right fzero, u, mul_assoc]
            rfl
  · -- Restore the scale by multiplying the residual factor and the pulled-back scale factor.
    intro test residual weight hweight factor heq
    let kill := ∃ i, (factors i).isZero = true ∧ weight i ≠ 0
    let exponent (j : Fin child.generalizedDim) := ∑ i, (factors i).exponent j * weight i
    have hexp : 0 ≤ exponent := fun j ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((factors i).exponent_nonneg j) (hweight i)
    let unit := factor.unit ∘ forget
    have hUnitA : AnalyticOnNhd ℝ unit W := fun z hz ↦
      (factor.analytic_unit _ (hForgetW hz)).comp (hForgetA z hz)
    have hUnitN (x) (hx : x ∈ closure D) : unit (monomialFeatureLift powers x) ≠ 0 := by
      simpa only [unit, Function.comp_apply, hForget] using factor.unit_ne x (hSub hx)
    have hScaleN (x) (hx : x ∈ closure D) : units weight (monomialFeatureLift powers x) ≠ 0 :=
      ne_of_gt (hRow x hx weight hweight).1
    refine MixedFeatureFactor.existsOfProductFormula factor.isZero (decide kill)
      factor.exponent_nonneg hexp hUnitA (hUnits weight) hUnitN hScaleN ?_
    intro x hx
    have hxD : x ∈ D := hx
    have hxK := subset_closure hxD
    have hValue : residual (child.eval x) = if factor.isZero then 0 else
        unit (monomialFeatureLift powers x) * ∏ j, x.1 j ^ factor.exponent j := by
      simpa only [unit, MixedFeatureChart.eval, Function.comp_apply, hForget] using
        factor.factor_eq x (hChild hxD)
    have hScale : (∏ i, (child.eval x).1 i ^ weight i) = if decide kill then 0 else
        units weight (monomialFeatureLift powers x) * ∏ j, x.1 j ^ exponent j := by
      have hProduct := (hRow x hxK weight hweight).2
      by_cases hk : kill
      · have hk' : ∃ i, (factors i).isZero = true ∧ weight i ≠ 0 := hk
        simpa only [decide_eq_true hk, ite_true, ite_eq_left hk'] using hProduct
      · have hk' : ¬ ∃ i, (factors i).isZero = true ∧ weight i ≠ 0 := hk
        simpa only [decide_eq_false hk, Bool.false_eq_true, ite_false, ite_eq_right hk', exponent] using
          hProduct
    exact ((congrArg test (hC x hxK)).trans (heq _ (hParent hxD))).trans (congrArg₂ (· * ·) hValue hScale)

/-- A finite chart cover for a normalized residual gives
a finite cover of its image under a modification. On that image the modified
test remains normalized after restoring its monomial scale, and the inherited
factors and physical dimension bound are preserved. -/
private lemma MixedFeatureChart.existsScaledImageCover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    (test : E → ℝ) (residual : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) → ℝ)
    (weight : Fin parent.generalizedDim → ℝ) (hWeight : 0 ≤ weight)
    (hScale : ∀ y ∈ parent.domain, test (parent.eval y) = residual y * ∏ i, y.1 i ^ weight i)
    {patch : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (children : Finset (MixedFeatureChart (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))))
    (hCover : ∀ y ∈ patch ∩ parent.domain, ∃ c ∈ children, y ∈ c.eval '' c.domain)
    (hFactors : ∀ c ∈ children, Nonempty (MixedFeatureFactor c residual) ∧
      ∀ i : Fin parent.generalizedDim, Nonempty (MixedFeatureFactor c (fun z ↦ z.1 i)))
    (hOrthant : ∀ c ∈ children, ∀ x ∈ c.domain, 0 ≤ (c.eval x).1)
    {inherited : Set (E → ℝ)} (hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g))
    {dim : ℕ} (hDim : ∀ c ∈ children, c.generalizedDim + c.ordinaryDim ≤ dim) :
    ∃ charts : Finset (MixedFeatureChart E),
      (∀ c ∈ charts, Nonempty (MixedFeatureFactor c test) ∧
        (∀ g ∈ inherited, Nonempty (MixedFeatureFactor c g)) ∧
        c.generalizedDim + c.ordinaryDim ≤ dim ∧ c.eval '' c.domain ⊆ parent.eval '' parent.domain) ∧
      ∀ z ∈ parent.eval '' (patch ∩ parent.domain), ∃ c ∈ charts, z ∈ c.eval '' c.domain := by
  classical
  -- Compose each child once and retain its exact image, including the restriction.
  have hComp (c : children) : ∃ C : MixedFeatureChart E,
      C.eval '' C.domain = parent.eval '' (c.val.eval '' (c.val.domain ∩ c.val.eval ⁻¹' parent.domain)) ∧
      Nonempty (MixedFeatureFactor C test) ∧
      (∀ g ∈ inherited, Nonempty (MixedFeatureFactor C g)) ∧ C.generalizedDim + C.ordinaryDim ≤ dim := by
    obtain ⟨hr, hs⟩ := hFactors c.val c.property
    obtain ⟨C, hg, ho, himage, _, hkeep, hscale⟩ := parent.existsPullbackChartWithDims c.val
      (fun i ↦ Classical.choice (hs i)) (hOrthant c.val c.property)
    exact ⟨C, himage, hscale test residual weight hWeight (Classical.choice hr) hScale,
      fun g hg ↦ hkeep g (Classical.choice (hInherited g hg)),
      (congrArg₂ (· + ·) hg ho).symm ▸ hDim c.val c.property⟩
  choose post hImage hFactor hKeep hBound using hComp
  refine ⟨children.attach.image post, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨hFactor b, hKeep b, hBound b, ?_⟩
    rw [hImage b]
    refine Set.image_mono ?_
    rintro y ⟨x, hx, hy⟩
    rw [← hy]
    exact hx.2
  · -- A preimage of a point in the patch determines a covering child and its composite.
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨c, hc, x, hx, rfl⟩ := hCover y hy
    let b : children := ⟨c, hc⟩
    refine ⟨post b, Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [hImage b]
    exact ⟨c.eval x, ⟨x, ⟨hx, hy.2⟩, rfl⟩, rfl⟩

/-- Restricting compact child cores over a closed parent
patch preserves compactness and coverage in the composed charts. -/
lemma MixedFeatureChart.exists_scaled_image_core_cover {E J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (parent : MixedFeatureChart E)
    (test : E → ℝ) (residual : MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim) → ℝ)
    (weight : Fin parent.generalizedDim → ℝ) (hWeight : 0 ≤ weight)
    (hScale : ∀ y ∈ parent.domain, test (parent.eval y) = residual y * ∏ i, y.1 i ^ weight i)
    {patch : Set (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim))}
    (hClosed : IsClosed patch) (hPatch : patch ⊆ parent.domain)
    (children : J → MixedFeatureChart (MixedAxes (Fin parent.generalizedDim) (Fin parent.ordinaryDim)))
    (core : ∀ c, Set (MixedAxes (Fin (children c).generalizedDim) (Fin (children c).ordinaryDim)))
    (hCore : ∀ c, IsCompact (core c) ∧ core c ⊆ (children c).domain)
    (hCover : ∀ y ∈ patch, ∃ c, y ∈ (children c).eval '' core c)
    (hFactors : ∀ c, Nonempty (MixedFeatureFactor (children c) residual) ∧
      ∀ i : Fin parent.generalizedDim, Nonempty (MixedFeatureFactor (children c) (fun z ↦ z.1 i)))
    (hOrthant : ∀ c, ∀ x ∈ (children c).domain, 0 ≤ ((children c).eval x).1)
    {inherited : Set (E → ℝ)} (hInherited : ∀ g ∈ inherited, Nonempty (MixedFeatureFactor parent g)) :
    ∃ (post : J → MixedFeatureChart E)
      (postCore : ∀ c, Set (MixedAxes (Fin (post c).generalizedDim) (Fin (post c).ordinaryDim))),
      (∀ c, IsCompact (postCore c) ∧ postCore c ⊆ (post c).domain ∧
        (post c).eval '' postCore c = parent.eval '' ((children c).eval '' (core c ∩ (children c).eval ⁻¹' patch)) ∧
        (post c).generalizedDim = (children c).generalizedDim ∧ (post c).ordinaryDim = (children c).ordinaryDim ∧
        Nonempty (MixedFeatureFactor (post c) test) ∧
        (∀ g ∈ inherited, Nonempty (MixedFeatureFactor (post c) g)) ∧
        (post c).eval '' (post c).domain ⊆ parent.eval '' parent.domain) ∧
      ∀ z ∈ parent.eval '' patch, ∃ c, z ∈ (post c).eval '' postCore c := by
  classical
  -- Restrict a core before composing; continuity is only needed on that compact set.
  have hPost (c : J) : ∃ (C : MixedFeatureChart E) (K : Set (MixedAxes (Fin C.generalizedDim) (Fin C.ordinaryDim))),
      IsCompact K ∧ K ⊆ C.domain ∧
      C.eval '' K = parent.eval '' ((children c).eval '' (core c ∩ (children c).eval ⁻¹' patch)) ∧
      C.generalizedDim = (children c).generalizedDim ∧ C.ordinaryDim = (children c).ordinaryDim ∧
      Nonempty (MixedFeatureFactor C test) ∧
      (∀ g ∈ inherited, Nonempty (MixedFeatureFactor C g)) ∧
      C.eval '' C.domain ⊆ parent.eval '' parent.domain := by
    obtain ⟨hr, hs⟩ := hFactors c
    let child := children c
    obtain ⟨C, hg, ho, hImage, hTransport, hKeep, hRestore⟩ := parent.existsPullbackChartWithDims child
      (fun i ↦ Classical.choice (hs i)) (hOrthant c)
    obtain ⟨hCompact, hDom⟩ := hCore c
    have hCont : ContinuousOn child.eval (core c) := child.continuousOn_eval.mono
      (fun _ hx ↦ child.mapsTo_featureOpen (child.domain_subset (hDom hx)))
    have hSub : core c ∩ child.eval ⁻¹' patch ⊆ child.domain ∩ child.eval ⁻¹' parent.domain :=
      fun _ hx ↦ ⟨hDom hx.1, hPatch hx.2⟩
    have hRestrict : IsCompact (core c ∩ child.eval ⁻¹' patch) := hCompact.of_isClosed_subset
      (hCont.preimage_isClosed_of_isClosed hCompact.isClosed hClosed) Set.inter_subset_left
    obtain ⟨K, hK, hKC, hKImage⟩ := hTransport _ hRestrict hSub
    refine ⟨C, K, hK, hKC, hKImage, hg, ho, hRestore test residual weight hWeight
      (Classical.choice hr) hScale, fun g hg ↦ hKeep g (Classical.choice (hInherited g hg)), ?_⟩
    rw [hImage]
    exact Set.image_mono fun _ ⟨x, hx, he⟩ ↦ he ▸ hx.2
  choose post postCore hPostSpec using hPost
  refine ⟨post, postCore, hPostSpec, ?_⟩
  -- A core witness above a point of the closed patch satisfies the restriction automatically.
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨c, x, hx, rfl⟩ := hCover y hy
  refine ⟨c, ?_⟩
  rw [(hPostSpec c).2.2.1]
  exact ⟨(children c).eval x, ⟨x, ⟨hx, hy⟩, rfl⟩, rfl⟩

/-- Finitely many analytic germs that are either zero
or units have a common open neighborhood realizing those factorizations. -/
private lemma existsCommonZeroUnitNeighborhood {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tests : Finset (E → ℝ)) (hTest : ∀ g ∈ tests, AnalyticAt ℝ g 0)
    (hGerms : ∀ g ∈ tests, g 0 ≠ 0 ∨ g =ᶠ[𝓝 0] 0) :
    ∃ W : Set E, IsOpen W ∧ 0 ∈ W ∧ ∀ g ∈ tests, AnalyticOnNhd ℝ g W ∧
      ((g 0 = 0 → ∀ z ∈ W, g z = 0) ∧ (g 0 ≠ 0 → ∀ z ∈ W, g z ≠ 0)) := by
  -- Each test has the prescribed property eventually; intersect the finitely many conditions.
  let good (g : E → ℝ) (z : E) := AnalyticAt ℝ g z ∧
    (g 0 = 0 → g z = 0) ∧ (g 0 ≠ 0 → g z ≠ 0)
  have hGood (g) (hg : g ∈ tests) : ∀ᶠ z in 𝓝 (0 : E), good g z := by
    have ha : ∀ᶠ z in 𝓝 (0 : E), AnalyticAt ℝ g z :=
      (isOpen_analyticAt ℝ g).mem_nhds (hTest g hg)
    obtain hn | hz := hGerms g hg
    · have hne : ∀ᶠ z in 𝓝 (0 : E), g z ≠ 0 :=
        (hTest g hg).continuousAt (isOpen_ne.mem_nhds hn)
      filter_upwards [ha, hne] with z hza hzn
      exact ⟨hza, fun h ↦ (hn h).elim, fun _ ↦ hzn⟩
    · have heval : g 0 = 0 := hz.eq_of_nhds
      filter_upwards [ha, hz] with z hza hzz
      exact ⟨hza, fun _ ↦ hzz, fun h ↦ (h heval).elim⟩
  have hAll : {z : E | ∀ g ∈ tests, good g z} ∈ 𝓝 (0 : E) :=
    (Filter.eventually_all_finset tests).mpr hGood
  obtain ⟨W, hSub, hOpen, hZero⟩ := mem_nhds_iff.mp hAll
  exact ⟨W, hOpen, hZero, fun g hg ↦ ⟨fun z hz ↦ hSub hz g hg |>.1,
    fun he z hz ↦ (hSub hz g hg).2.1 he, fun hn z hz ↦ (hSub hz g hg).2.2 hn⟩⟩

/-- If every test is a physical zero germ or a unit at the center,
one restriction of the original monomial lift already normalizes the family. -/
lemma exists_zero_unit_mixed_chart {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (powers : α → ι → ℝ) (hPowers : ∀ a j, 0 ≤ powers a j)
    {U : Set (MixedAxes α κ)} (hU : U ∈ 𝓝 0)
    (tests : Finset (MixedAxes α κ → ℝ)) (hTest : ∀ g ∈ tests, AnalyticAt ℝ g 0)
    (hCenter : monomialFeatureLift powers (0 : MixedAxes ι κ) = 0)
    (hGerms : ∀ g ∈ tests, g 0 ≠ 0 ∨
      ∀ᶠ x : MixedAxes ι κ in 𝓝 0, 0 ≤ x.1 → g (monomialFeatureLift powers x) = 0) :
    ∃ V : Set (MixedAxes ι κ), IsOpen V ∧ 0 ∈ V ∧
      ∃ (C : MixedFeatureChart (MixedAxes α κ))
        (core : Set (MixedAxes (Fin C.generalizedDim) (Fin C.ordinaryDim))),
        IsCompact core ∧ core ⊆ C.domain ∧
        (∀ g ∈ tests, Nonempty (MixedFeatureFactor C g)) ∧
        C.generalizedDim + C.ordinaryDim = Fintype.card ι + Fintype.card κ ∧
        C.eval '' C.domain ⊆ U ∩ monomialFeatureLift powers '' {u | 0 ≤ u.1} ∧
        ∀ x ∈ V, 0 ≤ x.1 → monomialFeatureLift powers x ∈ C.eval '' core := by
  classical
  -- Only the unit factors need a feature-space neighborhood; vanishing is tested physically.
  let live := tests.filter fun g ↦ g 0 ≠ 0
  have hlive (g) (hg : g ∈ live) := Finset.mem_filter.mp hg
  obtain ⟨W, hW, hW0, hTests⟩ := existsCommonZeroUnitNeighborhood live
    (fun g hg ↦ hTest g (hlive g hg).1) (fun g hg ↦ .inl (hlive g hg).2)
  have hZero : ∀ᶠ x : MixedAxes ι κ in 𝓝 0,
      ∀ g ∈ tests, g 0 = 0 → 0 ≤ x.1 → g (monomialFeatureLift powers x) = 0 := by
    refine (Filter.eventually_all_finset tests).mpr ?_
    intro g hg
    obtain hNe | hVan := hGerms g hg
    · exact Filter.Eventually.of_forall fun _ he ↦ (hNe he).elim
    · exact hVan.mono fun _ hx _ ↦ hx
  let i := Fintype.equivFin ι
  let k := Fintype.equivFin κ
  let a := Fintype.equivFin α
  let indexed (b : Fin (Fintype.card α)) (j : Fin (Fintype.card ι)) := powers (a.symm b) (i.symm j)
  have hIndexed (b j) : 0 ≤ indexed b j := hPowers _ _
  let decode (x : MixedAxes (Fin (Fintype.card ι)) (Fin (Fintype.card κ))) : MixedAxes ι κ :=
    (fun j ↦ x.1 (i j), fun l ↦ x.2 (k l))
  let encode (u : MixedAxes ι κ) : MixedAxes (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) :=
    (fun j ↦ u.1 (i.symm j), fun l ↦ u.2 (k.symm l))
  have hDecode : Continuous decode :=
    (continuous_pi fun j ↦ (continuous_apply (i j)).comp continuous_fst).prodMk
      (continuous_pi fun l ↦ (continuous_apply (k l)).comp continuous_snd)
  have hDecode0 : decode 0 = 0 := rfl
  have hEncode : Continuous encode :=
    (continuous_pi fun j ↦ (continuous_apply (i.symm j)).comp continuous_fst).prodMk
      (continuous_pi fun l ↦ (continuous_apply (k.symm l)).comp continuous_snd)
  have hInv (u) : decode (encode u) = u := by
    simp only [decode, encode, Equiv.symm_apply_apply, Prod.mk.eta]
  let read (z : MixedAxes (Fin (Fintype.card α)) (Fin (Fintype.card κ))) : MixedAxes α κ :=
    (fun b ↦ z.1 (a b), fun l ↦ z.2 (k l))
  have hRead (z) : AnalyticAt ℝ read z :=
    (AnalyticAt.pi fun b ↦ analyticAt_mixedFeatureProjection (a b) z).prod
      (AnalyticAt.pi fun l ↦
        ((ContinuousLinearMap.proj (k l) : (Fin (Fintype.card κ) → ℝ) →L[ℝ] ℝ).analyticAt _).comp
          analyticAt_snd)
  have hReadC : Continuous read := continuous_iff_continuousAt.mpr fun z ↦ (hRead z).continuousAt
  -- Reindex only the features and axes; evaluation is the original mixed lift.
  have hEval (x) : read (monomialFeatureLift indexed x) = monomialFeatureLift powers (decode x) := by
    refine Prod.ext (funext fun b ↦ ?_) rfl
    simp only [read, monomialFeatureLift, indexed, decode, Equiv.symm_apply_apply]
    exact Fintype.prod_equiv i.symm _ _ (fun j ↦ congrArg (fun l ↦ x.1 l ^ powers b (i.symm j))
      (i.apply_symm_apply j).symm)
  let W' := read ⁻¹' W
  let pre := monomialFeatureLift indexed ⁻¹' W'
  have hW' : IsOpen W' := hW.preimage hReadC
  have hPre : IsOpen pre := hW'.preimage (continuous_monomialFeatureLift hIndexed)
  have hPre0 : 0 ∈ pre := by
    have hRead0 := (hEval 0).trans ((congrArg (monomialFeatureLift powers) hDecode0).trans hCenter)
    have hMem : read (monomialFeatureLift indexed 0) ∈ W := hRead0.symm ▸ hW0
    exact hMem
  have hDecodeZero : ∀ᶠ x in 𝓝 0, ∀ g ∈ tests,
      g 0 = 0 → 0 ≤ (decode x).1 → g (monomialFeatureLift powers (decode x)) = 0 := by
    have hAt : Filter.Tendsto decode (𝓝 0) (𝓝 0) := hDecode0 ▸ hDecode.continuousAt
    exact hAt.eventually hZero
  have hRead0 := (hEval 0).trans ((congrArg (monomialFeatureLift powers) hDecode0).trans hCenter)
  -- Pull the neighborhood back at the actual value of the composite.
  have hReadU : U ∈ 𝓝 ((read ∘ monomialFeatureLift indexed) 0) := by
    rw [Function.comp_apply, hRead0]
    exact hU
  have hNearU : ∀ᶠ x in 𝓝 0, read (monomialFeatureLift indexed x) ∈ U :=
    ((hReadC.comp (continuous_monomialFeatureLift hIndexed)).continuousAt.tendsto) hReadU
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hPre.mem_nhds hPre0) (hDecodeZero.and hNearU))
  let O : Set (MixedAxes (Fin (Fintype.card ι)) (Fin (Fintype.card κ))) := Metric.ball 0 (r / 2)
  let K : Set (MixedAxes (Fin (Fintype.card ι)) (Fin (Fintype.card κ))) :=
    Metric.closedBall 0 (r / 2) ∩ {x | 0 ≤ x.1}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hKW : Set.MapsTo (monomialFeatureLift indexed) K W' := fun _ hx ↦
    (hBall ((Metric.closedBall_subset_ball (half_lt_self hr)) hx.1)).1
  have hDomK : O ∩ {x | 0 ≤ x.1} ⊆ K := fun _ hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  let C : MixedFeatureChart (MixedAxes α κ) :=
    { generalizedDim := Fintype.card ι
      ordinaryDim := Fintype.card κ
      featureCount := Fintype.card α
      powers := indexed
      powers_nonneg := hIndexed
      openDomain := O
      isOpen_openDomain := Metric.isOpen_ball
      enclosure := K
      isCompact_enclosure := hK
      enclosure_nonneg := fun _ hx ↦ hx.2
      domain_subset := hDomK
      featureOpen := W'
      isOpen_featureOpen := hW'
      mapsTo_featureOpen := hKW
      coordinates := read
      analytic_coordinates := fun z _ ↦ hRead z }
  -- Use a smaller closed ball for the core, leaving room inside the chart domain.
  let V := encode ⁻¹' Metric.ball 0 (r / 4)
  let core : Set (MixedAxes (Fin C.generalizedDim) (Fin C.ordinaryDim)) :=
    Metric.closedBall 0 (r / 4) ∩ {x | 0 ≤ x.1}
  have hCore : IsCompact core :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_fst)
  have hCoreSub : core ⊆ C.domain := fun _ hx ↦
    ⟨Metric.closedBall_subset_ball (by linarith) hx.1, hx.2⟩
  have hV0 : (0 : MixedAxes ι κ) ∈ V := Metric.mem_ball_self (by positivity)
  refine ⟨V, Metric.isOpen_ball.preimage hEncode, hV0, C, core, hCore, hCoreSub, ?_, rfl, ?_, ?_⟩
  · -- Use exponent zero and choose a unit only on the nonzero branch.
    intro g hg
    by_cases hz : g 0 = 0
    · refine ⟨⟨true, 0, fun _ ↦ le_rfl, fun _ ↦ 1, fun _ _ ↦ analyticAt_const,
        fun _ _ ↦ one_ne_zero, ?_⟩⟩
      intro x hx
      have hVan := (hBall (Metric.ball_subset_ball (half_le_self hr.le) hx.1)).2.1
      have hxPos : 0 ≤ (decode x).1 := fun j ↦ hx.2 (i j)
      exact (congrArg g (hEval x)).trans (hVan g hg hz hxPos)
    · have hgLive : g ∈ live := Finset.mem_filter.mpr ⟨hg, hz⟩
      have hUnit (z) (hZ : z ∈ W') : AnalyticAt ℝ (g ∘ read) z :=
        ((hTests g hgLive).1 _ hZ).comp (hRead z)
      refine ⟨⟨false, 0, fun _ ↦ le_rfl, g ∘ read, hUnit,
        fun _ hx ↦ (hTests g hgLive).2.2 hz _ (hKW hx), ?_⟩⟩
      intro x _
      simp only [C, Bool.false_eq_true, ite_false, Pi.zero_apply, Real.rpow_zero,
        Finset.prod_const_one, mul_one, Function.comp_apply]
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨(hBall (Metric.ball_subset_ball (half_le_self hr.le) hx.1)).2.2,
      ⟨decode x, fun j ↦ hx.2 (i j), (hEval x).symm⟩⟩
  · intro u hu hnonneg
    exact ⟨encode u, ⟨Metric.ball_subset_closedBall hu, fun j ↦ hnonneg (i.symm j)⟩,
      (hEval (encode u)).trans (congrArg (monomialFeatureLift powers) (hInv u))⟩

/-- An ordinary line through the physical origin has fixed
generalized coordinates, including at boundary points of the orthant. -/
@[expose] def mixedOrdinaryLine {n k : ℕ} (direction : Fin k → ℝ) (t : ℝ) :
    MixedAxes (Fin n) (Fin k) := (0, t • direction)

end GeneralizedSemianalytic
