/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fintype.BigOperators
public import ReasLib.Analysis.Analytic.Rpow
public import ReasLib.Analysis.SpecialFunctions.Monomial

/-!
# Monomial feature lifts and recentering

A feature lift evaluates finitely many real-exponent monomials in the
generalized coordinates and carries along the ordinary coordinates.
When the inner generalized outputs are zero or monomials times positive
analytic units, adjoining the monomials with the pulled-back exponent
vectors makes the outer features analytic in the enlarged tuple.

Recentering at a face keeps the retained axes and treats increments in the
positive axes as ordinary coordinates. Where the translated axes stay
positive, the old features are analytic in the new ones. The module also
shows that multiplying a normalized residual by a pulled-back monomial
power preserves its form as zero or a monomial times a nonvanishing
analytic unit.
-/

public section

namespace GeneralizedSemianalytic

/-- Independent monomial features on the generalized
coordinates, together with the unmodified ordinary coordinates. -/
@[expose] noncomputable def monomialFeatureLift {ι κ α : Type*} [Fintype ι]
    (features : α → ι → ℝ) (x : (ι → ℝ) × (κ → ℝ)) : (α → ℝ) × (κ → ℝ) :=
  (fun a ↦ ∏ j, x.1 j ^ features a j, x.2)

/-- A mixed map whose generalized outputs are pinned or monomials times positive
analytic units has an analytic realization of its whole outer feature tuple on the
patch. The realization uses independent enlarged feature coordinates obtained by
adjoining the finitely many pulled-back exponent vectors. The analytic ordinary
outputs may have either sign. -/
lemma exists_analytic_pullback_featureLift {ι κ η τ α β : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [Fintype τ] [Fintype α] [Fintype β]
    {S : Set ((ι → ℝ) × (κ → ℝ))} (hS : ∀ x ∈ S, 0 ≤ x.1)
    (features : α → ι → ℝ) (pinned : η → Bool)
    (exponent : η → ι → ℝ) (he : ∀ i, 0 ≤ exponent i)
    (unit : η → (α → ℝ) × (κ → ℝ) → ℝ)
    (signed : ((α → ℝ) × (κ → ℝ)) → (τ → ℝ))
    (hu : ∀ x ∈ S, ∀ i, 0 < unit i (monomialFeatureLift features x))
    (ha : ∀ x ∈ S, ∀ i, AnalyticAt ℝ (unit i) (monomialFeatureLift features x))
    (hs : ∀ x ∈ S, AnalyticAt ℝ signed (monomialFeatureLift features x))
    (outer : β → η → ℝ) (ho : ∀ b, 0 ≤ outer b) :
    ∃ (extra : β → ι → ℝ), (∀ b, 0 ≤ extra b) ∧
      ∃ (lift : ((α ⊕ β → ℝ) × (κ → ℝ)) → (β → ℝ) × (τ → ℝ)),
        ∀ x ∈ S,
          AnalyticAt ℝ lift (monomialFeatureLift (Sum.elim features extra) x) ∧
          lift (monomialFeatureLift (Sum.elim features extra) x) =
            monomialFeatureLift outer
              (fun i ↦ if pinned i then 0 else
                (∏ j, x.1 j ^ exponent i j) * unit i (monomialFeatureLift features x),
               signed (monomialFeatureLift features x)) := by
  classical
  let extra (b : β) (j : ι) := ∑ i, exponent i j * outer b i
  let forget : ((α ⊕ β → ℝ) × (κ → ℝ)) → (α → ℝ) × (κ → ℝ) :=
    fun z ↦ (fun a ↦ z.1 (.inl a), z.2)
  let candidate (b : β) (z : (α ⊕ β → ℝ) × (κ → ℝ)) : ℝ :=
    if ∃ i, pinned i = true ∧ outer b i ≠ 0 then 0 else
      z.1 (.inr b) * ∏ i, unit i (forget z) ^ outer b i
  refine ⟨extra, fun b j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (he i j) (ho b i),
    fun z ↦ (fun b ↦ candidate b z, signed (forget z)), ?_⟩
  intro x hx
  let z := monomialFeatureLift (Sum.elim features extra) x
  have hProjection (i : α ⊕ β) : AnalyticAt ℝ (fun q : (α ⊕ β → ℝ) × (κ → ℝ) ↦ q.1 i) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ β ↦ ℝ) i).analyticAt _ |>.comp analyticAt_fst
  have hForget : AnalyticAt ℝ forget z :=
    (AnalyticAt.pi fun a ↦ hProjection (.inl a)).prod analyticAt_snd
  have hForgetValue : forget z = monomialFeatureLift features x := rfl
  -- Each first component uses one new monomial and the old positive units.
  have hCandidate (b : β) : AnalyticAt ℝ (candidate b) z := by
    by_cases h : ∃ i, pinned i = true ∧ outer b i ≠ 0
    · simpa only [candidate, ite_eq_left h] using (analyticAt_const (v := (0 : ℝ)) (x := z))
    · simp only [candidate, ite_eq_right h]
      refine (hProjection (.inr b)).mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
      have hPos : 0 < unit i (forget z) := hForgetValue.symm ▸ hu x hx i
      exact AnalyticAt.rpow_const_of_pos ((ha x hx i).comp_of_eq hForget hForgetValue) hPos _
  refine ⟨(AnalyticAt.pi hCandidate).prod ((hs x hx).comp_of_eq hForget hForgetValue), ?_⟩
  -- At actual feature points the new analytic tuple computes the outer features.
  refine Prod.ext (funext fun b ↦ ?_) rfl
  exact (Real.prod_rpow_pinned_monomial_mul pinned (hS x hx) he (ho b) (fun i ↦ (hu x hx i).le)).symm

/-- Copy the retained generalized coordinates and translate the two blocks
of ordinary increments by the specified generalized and ordinary origins,
respectively. -/
@[expose] def mixedRecenter {ι₀ ιp κ : Type*} (positive : ιp → ℝ) (ordinary : κ → ℝ)
    (x : (ι₀ → ℝ) × (ιp ⊕ κ → ℝ)) : (ι₀ ⊕ ιp → ℝ) × (κ → ℝ) :=
  (Sum.elim x.1 (fun i ↦ positive i + x.2 (.inl i)), fun k ↦ ordinary k + x.2 (.inr k))

/-- The recentering is a translation and a reindexing;
its preimage preserves the nonnegativity of the retained generalized axes. -/
lemma exists_mixedRecenter_preimage {ι₀ ιp κ : Type*} (positive : ιp → ℝ) (ordinary : κ → ℝ)
    {y : (ι₀ ⊕ ιp → ℝ) × (κ → ℝ)} (hy : ∀ i, 0 ≤ y.1 (.inl i)) :
    ∃ x : (ι₀ → ℝ) × (ιp ⊕ κ → ℝ), 0 ≤ x.1 ∧ mixedRecenter positive ordinary x = y := by
  -- Reverse the two translations while leaving the retained axes untouched.
  have unshift (origin value : ℝ) : origin + (value - origin) = value :=
    (add_comm _ _).trans (sub_add_cancel _ _)
  refine ⟨(fun i ↦ y.1 (.inl i), Sum.elim (fun i ↦ y.1 (.inr i) - positive i)
    (fun k ↦ y.2 k - ordinary k)), hy, Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)⟩
  · cases i with
    | inl => rfl
    | inr i => exact unshift (positive i) (y.1 (.inr i))
  · exact unshift (ordinary k) (y.2 k)

/-- After recentering at a face, the old monomial features are analytic expressions
in monomials on the retained axes and in the new ordinary coordinates at every
point where the translated generalized coordinates are positive. The same
realization translates the signed ordinary coordinates, including a ratio variable. -/
lemma exists_analytic_recentered_featureLift {ι₀ ιp κ α : Type*}
    [Fintype ι₀] [Fintype ιp] [Fintype κ] [Fintype α]
    (positive : ιp → ℝ) (ordinary : κ → ℝ) (features : α → ι₀ ⊕ ιp → ℝ) :
    ∃ lift : ((α → ℝ) × (ιp ⊕ κ → ℝ)) → (α → ℝ) × (κ → ℝ),
      ∀ x : (ι₀ → ℝ) × (ιp ⊕ κ → ℝ), (∀ i, 0 < positive i + x.2 (.inl i)) →
        AnalyticAt ℝ lift (monomialFeatureLift (fun a i ↦ features a (.inl i)) x) ∧
        lift (monomialFeatureLift (fun a i ↦ features a (.inl i)) x) =
          monomialFeatureLift features (mixedRecenter positive ordinary x) := by
  let ordinaryShift (i : ιp ⊕ κ) (z : (α → ℝ) × (ιp ⊕ κ → ℝ)) :=
    Sum.elim positive ordinary i + z.2 i
  let lifted (a : α) (z : (α → ℝ) × (ιp ⊕ κ → ℝ)) :=
    z.1 a * ∏ i, ordinaryShift (.inl i) z ^ features a (.inr i)
  refine ⟨fun z ↦ (fun a ↦ lifted a z, fun k ↦ ordinaryShift (.inr k) z), ?_⟩
  intro x hx
  let z := monomialFeatureLift (fun a i ↦ features a (.inl i)) x
  have hShift (i : ιp ⊕ κ) : AnalyticAt ℝ (ordinaryShift i) z :=
    analyticAt_const.add ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιp ⊕ κ ↦ ℝ) i).analyticAt
      z.2 |>.comp analyticAt_snd)
  have hFeature (a : α) : AnalyticAt ℝ (lifted a) z := by
    -- The new independent monomial coordinate accounts for all retained axes.
    have hProj : AnalyticAt ℝ (fun q : (α → ℝ) × (ιp ⊕ κ → ℝ) ↦ q.1 a) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a).analyticAt z.1 |>.comp analyticAt_fst
    exact hProj.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
      AnalyticAt.rpow_const_of_pos (hShift (.inl i)) (hx i) _)
  refine ⟨(AnalyticAt.pi hFeature).prod (AnalyticAt.pi fun k ↦ hShift (.inr k)), ?_⟩
  -- Evaluate by splitting the old monomial product into its two sets of axes.
  refine Prod.ext (funext fun a ↦ ?_) rfl
  exact (Fintype.prod_sum_type fun i ↦
    (mixedRecenter positive ordinary x).1 i ^ features a i).symm

/-- Multiplication by a pulled-back monomial power preserves normalization as
either zero or a monomial times a nonvanishing analytic unit on the same set.
A pinned coordinate of nonzero effective weight forces the product to vanish. -/
lemma normalize_monomial_mul {ι η X E : Type*} [Fintype ι] [Fintype η]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X} (point : X → ι → ℝ)
    (hPoint : ∀ x ∈ S, 0 ≤ point x) (lift : X → E)
    (pinned : η → Bool) (exponent : η → ι → ℝ) (hExponent : ∀ i, 0 ≤ exponent i)
    (unit : η → E → ℝ) (hPos : ∀ x ∈ S, ∀ i, 0 < unit i (lift x))
    (hUnit : ∀ x ∈ S, ∀ i, AnalyticAt ℝ (unit i) (lift x))
    (least : η → ℝ) (hLeast : 0 ≤ least) (degree : ℕ) {residual : X → ℝ}
    (hResidual : (∀ x ∈ S, residual x = 0) ∨
      ∃ (β : ι → ℝ) (U : E → ℝ), 0 ≤ β ∧ ∀ x ∈ S,
        AnalyticAt ℝ U (lift x) ∧ U (lift x) ≠ 0 ∧ residual x = (∏ i, point x i ^ β i) * U (lift x)) :
    let modified (x : X) := (∏ i, (if pinned i then 0 else
      (∏ j, point x j ^ exponent i j) * unit i (lift x)) ^ least i) ^ degree * residual x
    (∀ x ∈ S, modified x = 0) ∨
      ∃ (β : ι → ℝ) (U : E → ℝ), 0 ≤ β ∧ ∀ x ∈ S,
        AnalyticAt ℝ U (lift x) ∧ U (lift x) ≠ 0 ∧ modified x = (∏ i, point x i ^ β i) * U (lift x) := by
  classical
  intro modified
  let weight (i : η) := least i * (degree : ℝ)
  let balance (j : ι) := ∑ i, exponent i j * weight i
  let scaleUnit (z : E) := ∏ i, unit i z ^ weight i
  have hWeight : 0 ≤ weight := fun i ↦ mul_nonneg (hLeast i) (Nat.cast_nonneg _)
  have hBalance : 0 ≤ balance := fun j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hExponent i j) (hWeight i)
  have hFactor (x : X) (hx : x ∈ S) : modified x =
      (if ∃ i, pinned i = true ∧ weight i ≠ 0 then 0 else
        (∏ j, point x j ^ balance j) * scaleUnit (lift x)) * residual x := by
    -- Pull back the power as a single weighted monomial, without cancelling it.
    let outputs (i : η) := if pinned i then 0 else
      (∏ j, point x j ^ exponent i j) * unit i (lift x)
    have hOutputs : 0 ≤ outputs := fun i ↦ by
      unfold outputs
      split
      · exact le_rfl
      · exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hPoint x hx j) _) (hPos x hx i).le
    exact congrArg (· * residual x) ((Real.prod_rpow_pow hOutputs least degree).trans
      (Real.prod_rpow_pinned_monomial_mul pinned (hPoint x hx) hExponent hWeight (fun i ↦ (hPos x hx i).le)))
  by_cases hKill : ∃ i, pinned i = true ∧ weight i ≠ 0
  · refine Or.inl fun x hx ↦ (hFactor x hx).trans ?_
    rw [ite_eq_left hKill, zero_mul]
  obtain hZero | ⟨β, U, hβ, hU⟩ := hResidual
  · exact Or.inl fun x hx ↦ (hFactor x hx).trans (mul_eq_zero_of_right _ (hZero x hx))
  refine Or.inr ⟨balance + β, fun z ↦ scaleUnit z * U z, fun j ↦ add_nonneg (hBalance j) (hβ j), ?_⟩
  intro x hx
  obtain ⟨hUAnalytic, hUne, hUEq⟩ := hU x hx
  -- Multiply the two analytic units and add their monomial exponents.
  have hScaleUnit : AnalyticAt ℝ scaleUnit (lift x) := Finset.analyticAt_fun_prod Finset.univ
    fun i _ ↦ AnalyticAt.rpow_const_of_pos (hUnit x hx i) (hPos x hx i) (weight i)
  have hScalePos : 0 < scaleUnit (lift x) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hPos x hx i) _
  refine ⟨hScaleUnit.mul hUAnalytic, mul_ne_zero hScalePos.ne' hUne, ?_⟩
  have hProduct : (∏ j, point x j ^ (balance + β) j) =
      (∏ j, point x j ^ balance j) * (∏ j, point x j ^ β j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_add_of_nonneg (hPoint x hx j) (hBalance j) (hβ j)
  rw [hFactor x hx, ite_eq_right hKill, hUEq, hProduct]
  exact mul_mul_mul_comm ..

end GeneralizedSemianalytic
