/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.DivergencePairing

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# The Sobolev space W¹,¹

On a Euclidean open set, `W11` is the submodule of scalar and vector `L¹`
pairs satisfying the weak gradient identity. Pairing the scalar component
with the divergence of an admissible test field gives the negative integral
of the inner product of the vector component with that field.

The module provides the two projections, their linearity laws, and the
integral of the norm of the weak gradient.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

open MeasureTheory

variable {d : ℕ}

private theorem integrable_inner_testField
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (g : Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))
    (v : AdmissibleTestField Ω) :
    Integrable (fun x ↦ inner ℝ (g x) (v.toTestFunction x)) (domainMeasure Ω) := by
  have hg : Integrable (fun x ↦ g x) (domainMeasure Ω) :=
    memLp_one_iff_integrable.mp (Lp.memLp g)
  refine hg.norm.mono' (hg.aestronglyMeasurable.inner
    v.toTestFunction.contDiff.continuous.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    have hv : ‖v.toTestFunction x‖ ≤ 1 := by
      by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      · exact v.norm_le_one x hx
      · have hzero : v.toTestFunction x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h ↦ hx (v.toTestFunction.tsupport_subset h))
        simp [hzero]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

/-- The Sobolev space `W¹,¹(Ω)`, realized as the canonical
submodule of `L¹(Ω) × L¹(Ω; ℝ^d)` cut out by the weak-gradient
integration-by-parts relation against admissible test fields. -/
@[expose] def w11Submodule
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ
      (MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ×
        MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)) where
  carrier := { f |
    ∀ v : AdmissibleTestField Ω,
      admissibleDivergencePairing f.1 v =
        -∫ x, inner ℝ (f.2 x) (v.toTestFunction x) ∂domainMeasure Ω }
  zero_mem' := by
    intro v
    change admissibleDivergencePairing 0 v =
      -∫ x, inner ℝ ((0 : Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)) x)
        (v.toTestFunction x) ∂domainMeasure Ω
    have hzero :
        (∫ x, inner ℝ ((0 : Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)) x)
          (v.toTestFunction x) ∂domainMeasure Ω) = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ (μ := domainMeasure Ω)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin d))
        (p := 1) (μ := domainMeasure Ω)] with x hx
      change (0 : Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)) x = 0 at hx
      rw [hx, inner_zero_left]
    rw [← admissibleDivergencePairingL1CLM_apply, map_zero, hzero, neg_zero]
  add_mem' := by
    intro f g hf hg v
    change admissibleDivergencePairing (f.1 + g.1) v =
      -∫ x, inner ℝ ((f.2 + g.2) x) (v.toTestFunction x) ∂domainMeasure Ω
    have hadd :
        (∫ x, inner ℝ ((f.2 + g.2) x) (v.toTestFunction x) ∂domainMeasure Ω) =
          (∫ x, inner ℝ (f.2 x) (v.toTestFunction x) ∂domainMeasure Ω) +
            ∫ x, inner ℝ (g.2 x) (v.toTestFunction x) ∂domainMeasure Ω := by
      rw [← integral_add (integrable_inner_testField f.2 v) (integrable_inner_testField g.2 v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f.2 g.2] with x hx
      rw [hx]
      exact inner_add_left _ _ _
    rw [← admissibleDivergencePairingL1CLM_apply, map_add,
      admissibleDivergencePairingL1CLM_apply, admissibleDivergencePairingL1CLM_apply,
      hf v, hg v, hadd, neg_add]
  smul_mem' := by
    intro a f hf v
    change admissibleDivergencePairing (a • f.1) v =
      -∫ x, inner ℝ ((a • f.2) x) (v.toTestFunction x) ∂domainMeasure Ω
    have hsmul :
        (∫ x, inner ℝ ((a • f.2) x) (v.toTestFunction x) ∂domainMeasure Ω) =
          a * ∫ x, inner ℝ (f.2 x) (v.toTestFunction x) ∂domainMeasure Ω := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a f.2] with x hx
      rw [hx]
      exact real_inner_smul_left _ _ _
    rw [← admissibleDivergencePairingL1CLM_apply, map_smul,
      admissibleDivergencePairingL1CLM_apply, hf v, hsmul, smul_eq_mul, mul_neg]

/-- A pair of scalar and vector `L¹(Ω)` classes belongs to the Sobolev submodule
exactly when it satisfies integration by parts against every admissible test field. -/
theorem mem_w11Submodule_iff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℝ 1 (domainMeasure Ω) × Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω)} :
    f ∈ w11Submodule Ω ↔
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing f.1 v =
          -∫ x, inner ℝ (f.2 x) (v.toTestFunction x) ∂domainMeasure Ω :=
  Iff.rfl

/-- An element of the domain-local Sobolev space `W¹,¹(Ω)`: a
pair `(f, g)` in the canonical Sobolev submodule whose first component is the
underlying `L¹(Ω)` function and whose second component is its weak gradient. -/
abbrev W11 (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  ↥(w11Submodule Ω)

/-- The Sobolev notation `W¹,¹(Ω)` for domain-local weakly
once-differentiable `L¹(Ω)` functions. -/
notation "W¹,¹(" Ω ")" => W11 Ω

namespace W11

/-- The canonical `L¹(Ω)` realization of a `W¹,¹(Ω)` element. -/
@[expose] def toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) :
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) :=
  f.1.1

/-- The weak gradient of a `W¹,¹(Ω)` element. -/
@[expose] def weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) :
    MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω) :=
  f.1.2

/-- Build an element of `W¹,¹(Ω)` from its `L¹(Ω)` realization, weak gradient,
and the defining integration-by-parts law. -/
@[expose]
def ofLp
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))
    (hPairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing toL1 v =
          -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω) :
    W11 Ω :=
  ⟨(toL1, weakGradient), hPairing⟩

/-- `ofLp` recovers the supplied `L¹(Ω)` function. -/
theorem ofLp_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))
    (hPairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing toL1 v =
          -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω) :
    (ofLp toL1 weakGradient hPairing).toL1 = toL1 := by
  rfl

/-- `ofLp` recovers the supplied weak gradient. -/
theorem ofLp_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω))
    (weakGradient : MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) 1 (domainMeasure Ω))
    (hPairing :
      ∀ v : AdmissibleTestField Ω,
        admissibleDivergencePairing toL1 v =
          -∫ x, inner ℝ (weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω) :
    (ofLp toL1 weakGradient hPairing).weakGradient = weakGradient := by
  rfl

/-- The defining weak-gradient integration-by-parts law for a `W¹,¹(Ω)`
element. -/
theorem pairing_eq_neg_integral_inner
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing f.toL1 v =
      -∫ x, inner ℝ (f.weakGradient x) (v.toTestFunction x) ∂domainMeasure Ω :=
  f.2 v

/-- Two `W¹,¹(Ω)` elements are equal once their `L¹(Ω)` realizations and weak gradients agree. -/
@[ext] theorem ext
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f g : W11 Ω}
    (htoL1 : f.toL1 = g.toL1)
    (hweakGradient : f.weakGradient = g.weakGradient) :
    f = g := by
  exact Subtype.ext (Prod.ext htoL1 hweakGradient)

/-- The underlying `L¹(Ω)` function of zero is zero. -/
@[simp] theorem zero_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    ((0 : W11 Ω).toL1) = 0 := rfl

/-- The weak gradient of zero is zero. -/
@[simp] theorem zero_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    ((0 : W11 Ω).weakGradient) = 0 := rfl

/-- The underlying `L¹(Ω)` function of a sum is the sum of the underlying functions. -/
@[simp] theorem add_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W11 Ω) :
    (f + g).toL1 = f.toL1 + g.toL1 := rfl

/-- The weak gradient of a sum is the sum of the weak gradients. -/
@[simp] theorem add_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W11 Ω) :
    (f + g).weakGradient = f.weakGradient + g.weakGradient := rfl

/-- Negation of a Sobolev element negates its underlying `L¹(Ω)` function. -/
@[simp] theorem neg_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) :
    (-f).toL1 = -f.toL1 := rfl

/-- Negation of a Sobolev element negates its weak gradient. -/
@[simp] theorem neg_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) :
    (-f).weakGradient = -f.weakGradient := rfl

/-- The underlying `L¹(Ω)` projection commutes with real scalar multiplication. -/
@[simp] theorem smul_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ) (f : W11 Ω) :
    (a • f).toL1 = a • f.toL1 := rfl

/-- The weak gradient commutes with real scalar multiplication. -/
@[simp] theorem smul_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (a : ℝ) (f : W11 Ω) :
    (a • f).weakGradient = a • f.weakGradient := rfl

/-- The underlying `L¹(Ω)` function of a difference is the difference of the underlying functions. -/
@[simp] theorem sub_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W11 Ω) :
    (f - g).toL1 = f.toL1 - g.toL1 := rfl

/-- The weak gradient of a difference is the difference of the weak gradients. -/
@[simp] theorem sub_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f g : W11 Ω) :
    (f - g).weakGradient = f.weakGradient - g.weakGradient := rfl

/-- The underlying `L¹(Ω)` projection commutes with natural scalar multiplication. -/
@[simp] theorem nsmul_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℕ) (f : W11 Ω) :
    (n • f).toL1 = n • f.toL1 := rfl

/-- The weak gradient commutes with natural scalar multiplication. -/
@[simp] theorem nsmul_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℕ) (f : W11 Ω) :
    (n • f).weakGradient = n • f.weakGradient := rfl

/-- The underlying `L¹(Ω)` projection commutes with integer scalar multiplication. -/
@[simp] theorem zsmul_toL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℤ) (f : W11 Ω) :
    (n • f).toL1 = n • f.toL1 := rfl

/-- The weak gradient commutes with integer scalar multiplication. -/
@[simp] theorem zsmul_weakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (n : ℤ) (f : W11 Ω) :
    (n • f).weakGradient = n • f.weakGradient := rfl

/-- The integral of the norm of the weak gradient of a `W¹,¹(Ω)` element. -/
@[expose]
def integralNormWeakGradient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) : ℝ :=
  ∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω

/-- The defining integral formula for `integralNormWeakGradient`. -/
theorem integralNormWeakGradient_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (f : W11 Ω) :
    f.integralNormWeakGradient = ∫ x, ‖f.weakGradient x‖ ∂domainMeasure Ω := rfl

end W11

end VariationalRegularization
