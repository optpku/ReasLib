/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Distribution.AdmissibleTestField
public import ReasLib.MeasureTheory.Measure.EuclideanDomain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Divergence of admissible test fields

The divergence of a compactly supported `C¹` test field on an open
Euclidean domain is the sum of the diagonal coordinate derivatives.
Each summand is continuous and compactly supported, so the divergence
has both properties and belongs to `L∞` for volume restricted to the
domain. This allows it to be paired by integration with `L¹` functions
in the definition of total variation.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

open scoped BigOperators

variable {d : ℕ}

/-- The coordinate divergence of an admissible test field on `Ω`. -/
@[expose]
def admissibleDivergence
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i

/-- The defining coordinate formula for `admissibleDivergence`. -/
theorem admissibleDivergence_def
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v x =
      ∑ i : Fin d, fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ)) i := rfl

/-- Negating an admissible field negates its divergence. -/
@[simp] lemma admissibleDivergence_negate
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v.negate x = -admissibleDivergence v x := by
  -- Rewrite the derivative of the negated test field once, then simplify the coordinate sum.
  have hneg : fderiv ℝ (⇑(-v.toTestFunction)) x = -fderiv ℝ v.toTestFunction x := by
    change fderiv ℝ (fun y => -v.toTestFunction y) x = -fderiv ℝ v.toTestFunction x
    simp
  rw [admissibleDivergence_def, admissibleDivergence_def, AdmissibleTestField.negate_toTestFunction]
  rw [hneg]
  simp

/-- The zero admissible field gives zero divergence. -/
@[simp] lemma AdmissibleTestField.divergence_zero
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence (AdmissibleTestField.zero Ω) x = 0 := by
  -- Rewrite the derivative of the zero test field and simplify the coordinate sum.
  have hzero :
      fderiv ℝ (⇑(0 : TestFunction Ω (EuclideanSpace ℝ (Fin d)) 1)) x = 0 := by
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (0 : EuclideanSpace ℝ (Fin d))) x = 0
    simp
  rw [admissibleDivergence_def, AdmissibleTestField.zero_toTestFunction, hzero]
  simp

/-- The divergence of an admissible test field is the sum of coordinate projections of its
derivative in the coordinate directions. -/
private lemma admissibleDivergence_eq_sum_projFDeriv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v x =
      ∑ i : Fin d, (ContinuousLinearMap.proj (R := ℝ) i)
        (fderiv ℝ v.toTestFunction x (EuclideanSpace.single i (1 : ℝ))) := by
  -- Replace raw coordinate access by the canonical projection map once and for all.
  rw [admissibleDivergence_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- The divergence of an admissible test field is the sum of the `PiLp` coordinates of its
derivative in the coordinate directions. -/
private lemma admissibleDivergence_eq_sum_ofLpFDeriv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    admissibleDivergence v x =
      ∑ i : Fin d,
        (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i := by
  -- Pass through the coordinate projection formula to the `PiLp` normal form.
  rw [admissibleDivergence_eq_sum_projFDeriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- Each coordinate summand in the divergence of an admissible test field is continuous. -/
private lemma admissibleDivergenceSummandContinuous
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω)
    (i : Fin d) :
    Continuous
      (fun x ↦
        (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i) := by
  -- Route correction: Lean normalizes Euclidean coordinates to the direct coordinate spelling here,
  -- so we prove continuity in that canonical form.
  -- The bundled derivative-evaluation map is continuous for `C¹` test fields.
  have hderiv :
      Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))) := by
    have happly :
        Continuous
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (fderiv ℝ v.toTestFunction p.1) p.2) :=
      v.toTestFunction.contDiff.continuous_fderiv_apply (by simp)
    -- Freeze the derivative direction to the `i`th basis vector.
    have hfreeze :
        Continuous
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (fderiv ℝ v.toTestFunction p.1) p.2)
              (x, WithLp.toLp 2 (Pi.single i (1 : ℝ)))) :=
      happly.comp (continuous_id.prodMk continuous_const)
    simpa [PiLp.toLp_single] using hfreeze
  -- Postcompose with the continuous coordinate projection.
  have happly :
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i
  have hcoord :
      Continuous
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
            (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ)))) :=
    happly.comp hderiv
  simpa using hcoord

/-- Each coordinate summand in the divergence of an admissible test field has compact support. -/
private lemma admissibleDivergenceSummandHasCompactSupport
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω)
    (i : Fin d) :
    HasCompactSupport
      (fun x ↦
        (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i) := by
  -- Route correction: the support lemma should use the same direct coordinate spelling as the
  -- main divergence formula, avoiding another projection-vs-coordinate normalization step.
  -- First keep the derivative evaluation in the stable fixed-direction spelling.
  have hderiv :
      HasCompactSupport
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))) := by
    simpa using
      (v.toTestFunction.hasCompactSupport.fderiv_apply ℝ (WithLp.toLp 2 (Pi.single i (1 : ℝ))))
  -- Then push compact support through the zero-preserving coordinate projection.
  have hcoord :
      HasCompactSupport
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i)
            (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ)))) :=
    hderiv.comp_left (g := fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) rfl
  simpa using hcoord

/-- The divergence of a compactly supported `C¹` admissible test field is continuous. -/
lemma admissibleDivergenceContinuous
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    Continuous (admissibleDivergence v) := by
  have hsum :
      admissibleDivergence v =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i := by
    -- Use the dedicated normalization lemma once at function level.
    funext x
    exact admissibleDivergence_eq_sum_ofLpFDeriv v x
  -- Rewrite once to the kernel-stable `PiLp` normal form and sum the coordinate lemmas there.
  rw [hsum]
  exact continuous_finsetSum Finset.univ fun i _ ↦ admissibleDivergenceSummandContinuous v i

/-- The finite sum of coordinate derivative evaluations of an admissible test field has
compact support. -/
private lemma admissibleDivergenceNormalizedHasCompactSupport
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i) := by
  let φ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i
  have hφ : ∀ i ∈ Finset.univ, HasCompactSupport (φ i) := by
    intro i _
    simpa [φ] using admissibleDivergenceSummandHasCompactSupport v i
  have hsum :
      (∑ i : Fin d, φ i) =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i := by
    -- Normalize the sum of functions to the pointwise finite sum.
    funext x
    simp [φ]
  -- Sum the coordinate support lemmas before transporting back to the source-facing divergence.
  rw [← hsum]
  exact HasCompactSupport.finset_sum (s := Finset.univ) hφ

/-- The divergence of a compactly supported `C¹` admissible test field has compact support. -/
lemma admissibleDivergenceHasCompactSupport
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    HasCompactSupport (admissibleDivergence v) := by
  have hsum :
      admissibleDivergence v =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, (fderiv ℝ v.toTestFunction x (PiLp.single 2 i (1 : ℝ))).ofLp i := by
    -- Use the dedicated normalization lemma once at function level.
    funext x
    exact admissibleDivergence_eq_sum_ofLpFDeriv v x
  -- Transport the normalized compact-support statement back to `admissibleDivergence`.
  rw [hsum]
  exact admissibleDivergenceNormalizedHasCompactSupport v

/-- The divergence of an admissible test field belongs to `L∞` for the restricted volume
measure on its open Euclidean domain. -/
lemma admissibleDivergenceMemLpTop
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω) :
    MeasureTheory.MemLp (admissibleDivergence v) ⊤ (domainMeasure Ω) :=
  (admissibleDivergenceContinuous v).memLp_top_of_hasCompactSupport
    (admissibleDivergenceHasCompactSupport v) (domainMeasure Ω)

end VariationalRegularization
