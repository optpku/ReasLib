module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Seminorm.OperatorNorm
public import ReasLib.Optimization.ContinuousLocation
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Operator norm for the continuous location smoothing map

The population weights define a tuple seminorm by scaling each component
by the square root of its weight and taking the Euclidean product norm.
For a nontrivial finite-dimensional real inner-product space, the
primal-dual norm of the weighted pairing is the square root of the total
population weight. The signed supremum over the two unit spheres has
the same value.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 6.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

@[expose] public noncomputable section

open Metric
open scoped BigOperators SeminormOperatorNorm

universe u v

namespace ContinuousLocation

variable {ι : Type v}

section Scale

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The componentwise scaling `u_j ↦ √m_j • u_j` on the Hilbert product
`PiLp 2 (fun _ : ι ↦ E)` behind the weighted tuple geometry. -/
def dualTupleScale
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weights : ContinuousLocationWeights ι) :
    PiLp 2 (fun _ : ι ↦ E) →L[ℝ] PiLp 2 (fun _ : ι ↦ E) :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).symm.toContinuousLinearMap) :
      (ι → E) →L[ℝ] PiLp 2 (fun _ : ι ↦ E)).comp
    ((ContinuousLinearMap.pi fun j ↦
      Real.sqrt (weights j : ℝ) • PiLp.proj 2 (fun _ : ι ↦ E) j) :
      PiLp 2 (fun _ : ι ↦ E) →L[ℝ] (ι → E))

/-- The `j`-th coordinate of `dualTupleScale E weights u` is
`√m_j • u_j`. -/
theorem dualTupleScale_apply
    (weights : ContinuousLocationWeights ι) (u : PiLp 2 (fun _ : ι ↦ E)) (j : ι) :
    dualTupleScale E weights u j =
      Real.sqrt (weights j : ℝ) • u j :=
  rfl

end Scale

section Geometry

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype ι]

/-- The weighted tuple seminorm is the pullback of the Hilbert product norm on
`PiLp 2 (fun _ : ι ↦ E)` along the coordinate scaling `dualTupleScale E weights`. -/
def dualTupleSeminorm
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weights : ContinuousLocationWeights ι) : Seminorm ℝ (PiLp 2 fun _ : ι ↦ E) :=
  Seminorm.comp
    (normSeminorm ℝ (PiLp 2 fun _ : ι ↦ E))
    (dualTupleScale E weights).toLinearMap

/-- Evaluating `dualTupleSeminorm E weights` gives the ambient norm of the
weighted scaling of the tuple. -/
theorem dualTupleSeminorm_eq_norm_scale
    (weights : ContinuousLocationWeights ι) (u : PiLp 2 (fun _ : ι ↦ E)) :
    dualTupleSeminorm E weights u =
      ‖dualTupleScale E weights u‖ :=
  rfl

/-- Under the identification of coordinate tuples with the Hilbert product, the pullback seminorm
equals the weighted tuple norm `continuousLocationDualTupleNorm E weights`. -/
theorem dualTupleSeminorm_apply
    (weights : ContinuousLocationWeights ι) (u : ι → E) :
    dualTupleSeminorm E weights (WithLp.toLp 2 u) =
      continuousLocationDualTupleNorm E weights u := by
  -- Unfold the pulled-back seminorm and evaluate the ambient `PiLp` norm after scaling.
  rw [dualTupleSeminorm_eq_norm_scale]
  rw [PiLp.norm_eq_of_L2]
  -- Each coordinate contributes `m_j * ‖u_j‖^2`, matching the textbook weighted tuple norm.
  rw [continuousLocationDualTupleNorm_def]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [dualTupleScale_apply, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (ContinuousLocationWeights.weights_pos weights j).le]

/-- Positive weights make the pullback seminorm `dualTupleSeminorm E weights`
nondegenerate, so the weighted tuple geometry is a genuine norm. -/
instance isNorm_dualTupleSeminorm
    (weights : ContinuousLocationWeights ι) :
    Seminorm.IsNorm (dualTupleSeminorm E weights : Seminorm ℝ (PiLp 2 (fun _ : ι ↦ E))) := by
  constructor
  intro u hu
  -- Vanishing of the pulled-back seminorm forces the scaled tuple to be zero in the ambient norm.
  have hscale_zero : dualTupleScale E weights u = 0 := by
    apply norm_eq_zero.mp
    simpa [dualTupleSeminorm_eq_norm_scale] using hu
  -- Positive weights make the componentwise scaling map injective.
  apply PiLp.ext
  intro j
  have hcoord :
      Real.sqrt (weights j : ℝ) • u j = 0 := by
    simpa [dualTupleScale_apply] using
      congrArg (fun v : PiLp 2 (fun _ : ι ↦ E) ↦ v j) hscale_zero
  have hsqrt_ne_zero : Real.sqrt (weights j : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (ContinuousLocationWeights.weights_pos weights j))
  exact (smul_eq_zero.mp hcoord).resolve_left hsqrt_ne_zero

/-- The continuous-location smoothing map on the Hilbert product, obtained by precomposing each
coordinate-tuple functional with the continuous linear equivalence from `PiLp 2 (fun _ : ι ↦ E)`. -/
abbrev smoothingMapPiLp
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weights : ContinuousLocationWeights ι) :=
  (ContinuousLinearMap.precomp ℝ
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).toContinuousLinearMap).comp
    (continuousLocationSmoothingMap E weights)

/-- The transported smoothing map evaluates to the signed weighted pairing
`∑ j, m_j * inner ℝ (u j) x`. -/
theorem smoothingMapPiLp_apply
    (weights : ContinuousLocationWeights ι) (x : E) (u : PiLp 2 (fun _ : ι ↦ E)) :
    smoothingMapPiLp E weights x u =
      ∑ j, (weights j : ℝ) * inner ℝ (u j) x := by
  simpa [smoothingMapPiLp] using
    continuousLocationSmoothingMap_apply weights x
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).toContinuousLinearMap u)

/-- The total of the positive population weights is strictly positive on a nonempty finite index type. -/
private lemma totalPopulation_pos
    (weights : ContinuousLocationWeights ι) [Nonempty ι] :
    0 < continuousLocationTotalPopulation weights := by
  classical
  obtain ⟨j0⟩ := ‹Nonempty ι›
  rw [continuousLocationTotalPopulation_def]
  have hnonneg : ∀ j : ι, 0 ≤ (weights j : ℝ) := by
    intro j
    exact le_of_lt (ContinuousLocationWeights.weights_pos weights j)
  exact lt_of_lt_of_le (ContinuousLocationWeights.weights_pos weights j0) <|
    Finset.single_le_sum (fun j _ ↦ hnonneg j) (by simp [hnonneg])

/-- The tuple with coordinates `√m_j • x` has Hilbert product norm `√P * ‖x‖` for total weight `P`. -/
private lemma norm_weightedConst
    (weights : ContinuousLocationWeights ι) (x : E) :
    ‖WithLp.toLp 2 (fun j : ι ↦ Real.sqrt (weights j : ℝ) • x)‖ =
      Real.sqrt (continuousLocationTotalPopulation weights) * ‖x‖ := by
  -- Compute the ambient `PiLp` norm coordinatewise and factor out the common `‖x‖²` term.
  rw [PiLp.norm_eq_of_L2]
  simp only [PiLp.toLp_apply]
  have hsum :
      ∑ j : ι, ‖Real.sqrt (weights j : ℝ) • x‖ ^ 2 =
        continuousLocationTotalPopulation weights * ‖x‖ ^ 2 := by
    calc
      ∑ j : ι, ‖Real.sqrt (weights j : ℝ) • x‖ ^ 2
          = ∑ j : ι, (weights j : ℝ) * ‖x‖ ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [norm_smul, Real.norm_eq_abs]
              rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                Real.sq_sqrt (ContinuousLocationWeights.weights_pos weights j).le]
      _ = (∑ j : ι, (weights j : ℝ)) * ‖x‖ ^ 2 := by
          rw [Finset.sum_mul]
      _ = continuousLocationTotalPopulation weights * ‖x‖ ^ 2 := by
          rw [continuousLocationTotalPopulation_def]
  have htotal_nonneg : 0 ≤ continuousLocationTotalPopulation weights := by
    rw [continuousLocationTotalPopulation_def]
    refine Finset.sum_nonneg ?_
    intro j hj
    exact le_of_lt (ContinuousLocationWeights.weights_pos weights j)
  -- Separate the square root of the product and simplify `√(‖x‖²)` back to `‖x‖`.
  rw [hsum, Real.sqrt_mul htotal_nonneg, Real.sqrt_sq (norm_nonneg x)]

/-- The signed weighted pairing of a vector and a Hilbert product tuple is bounded above by
the square root of the total population weight times the ambient vector norm and the weighted
tuple seminorm. -/
lemma pairing_le_sqrt_total_mul_norm_mul_seminorm
    (weights : ContinuousLocationWeights ι) (x : E) (u : PiLp 2 (fun _ : ι ↦ E)) :
    ∑ j, (weights j : ℝ) * inner ℝ (u j) x ≤
      Real.sqrt (continuousLocationTotalPopulation weights) * ‖x‖ *
        dualTupleSeminorm E weights u := by
  -- Rewrite the pairing as a `PiLp` inner product between the scaled tuple and a weighted
  -- constant tuple.
  have hpair :
      ∑ j, (weights j : ℝ) * inner ℝ (u j) x =
        inner ℝ (dualTupleScale E weights u)
          (WithLp.toLp 2 (fun j : ι ↦ Real.sqrt (weights j : ℝ) • x)) := by
    rw [PiLp.inner_apply]
    simp only [PiLp.toLp_apply]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hsqrt_mul := Real.mul_self_sqrt (ContinuousLocationWeights.weights_pos weights j).le
    rw [dualTupleScale_apply, real_inner_smul_left, real_inner_smul_right]
    calc
      (weights j : ℝ) * inner ℝ (u j) x
          = (Real.sqrt (weights j : ℝ) * Real.sqrt (weights j : ℝ)) * inner ℝ (u j) x := by
              rw [hsqrt_mul]
      _ = Real.sqrt (weights j : ℝ) * (Real.sqrt (weights j : ℝ) * inner ℝ (u j) x) := by
              ring
  -- Apply Cauchy-Schwarz and then evaluate the norm of the weighted constant tuple exactly.
  calc
    ∑ j, (weights j : ℝ) * inner ℝ (u j) x
        = inner ℝ (dualTupleScale E weights u)
            (WithLp.toLp 2 (fun j : ι ↦ Real.sqrt (weights j : ℝ) • x)) := hpair
    _ ≤ ‖dualTupleScale E weights u‖ *
          ‖WithLp.toLp 2 (fun j : ι ↦ Real.sqrt (weights j : ℝ) • x)‖ :=
        real_inner_le_norm _ _
    _ = dualTupleSeminorm E weights u *
          (Real.sqrt (continuousLocationTotalPopulation weights) * ‖x‖) := by
        rw [dualTupleSeminorm_eq_norm_scale,
          norm_weightedConst]
    _ = Real.sqrt (continuousLocationTotalPopulation weights) * ‖x‖ *
          dualTupleSeminorm E weights u := by
        ring

/-- For nonempty indices and a unit vector `e`, the constant tuple with value `(√P)⁻¹ • e` has
weighted norm one and attains the pairing value `√P`, where `P` is the total population weight. -/
private lemma constant_unit_witness
    (weights : ContinuousLocationWeights ι) [indices : Nonempty ι] {e : E} (he : ‖e‖ = 1) :
    continuousLocationDualTupleNorm E weights
        (fun _ : ι ↦ ((Real.sqrt (continuousLocationTotalPopulation weights))⁻¹ : ℝ) • e) = 1 ∧
      (∑ j, (weights j : ℝ) *
          inner ℝ ((((Real.sqrt (continuousLocationTotalPopulation weights))⁻¹ : ℝ) • e)) e) =
        Real.sqrt (continuousLocationTotalPopulation weights) := by
  let P := continuousLocationTotalPopulation weights
  let uStar : ι → E := fun _ ↦ ((Real.sqrt P)⁻¹ : ℝ) • e
  have hP_pos : 0 < P := totalPopulation_pos (weights := weights)
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.2 hP_pos
  have huStar_norm :
      continuousLocationDualTupleNorm E weights uStar = 1 := by
    -- Transport the weighted tuple norm to the ambient `PiLp` norm of the scaled constant tuple.
    rw [← dualTupleSeminorm_apply (E := E) weights uStar,
      dualTupleSeminorm_eq_norm_scale]
    have hscale :
        dualTupleScale E weights (WithLp.toLp 2 uStar) =
          WithLp.toLp 2 (fun j : ι ↦ Real.sqrt (weights j : ℝ) • (((Real.sqrt P)⁻¹ : ℝ) • e)) := by
      apply PiLp.ext
      intro j
      rw [dualTupleScale_apply, PiLp.toLp_apply, PiLp.toLp_apply]
    rw [hscale]
    rw [show
      ‖WithLp.toLp 2
          (fun j : ι ↦ Real.sqrt (weights j : ℝ) • (((Real.sqrt P)⁻¹ : ℝ) • e))‖ =
        Real.sqrt P * ‖((Real.sqrt P)⁻¹ : ℝ) • e‖ by
          simpa [P] using
            (norm_weightedConst (E := E) weights
              (((Real.sqrt P)⁻¹ : ℝ) • e))]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), he, mul_one,
      mul_inv_cancel₀ hsqrt_pos.ne']
  have huStar_pair :
      ∑ j, (weights j : ℝ) * inner ℝ (uStar j) e = Real.sqrt P := by
    -- The witness is constant, so the pairing collapses to `P / √P = √P`.
    calc
      ∑ j, (weights j : ℝ) * inner ℝ (uStar j) e
          = ∑ j, (weights j : ℝ) * (((Real.sqrt P)⁻¹ : ℝ) * inner ℝ e e) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [uStar, real_inner_smul_left, mul_assoc]
      _ = (∑ j, (weights j : ℝ)) * (((Real.sqrt P)⁻¹ : ℝ) * inner ℝ e e) := by
          rw [Finset.sum_mul]
      _ = P * (((Real.sqrt P)⁻¹ : ℝ) * 1) := by
          simpa [P, continuousLocationTotalPopulation_def, real_inner_self_eq_norm_sq, he]
      _ = Real.sqrt P := by
          rw [mul_one, ← div_eq_mul_inv, div_eq_iff hsqrt_pos.ne']
          exact (Real.mul_self_sqrt hP_pos.le).symm
  simpa [uStar, P] using And.intro huStar_norm huStar_pair

/-- For finitely many positive weights and a nontrivial finite-dimensional real inner-product space,
the induced norm of the transported smoothing map from the ambient norm to the dual of the
weighted tuple seminorm is the square root of the total population weight. -/
theorem primalDualOperatorNorm_eq_sqrt_totalPopulation
    [FiniteDimensional ℝ E] [Nontrivial E] (weights : ContinuousLocationWeights ι) :
    ‖(smoothingMapPiLp E weights).toLinearMap‖[normSeminorm ℝ E ⇀ dualTupleSeminorm E weights,*] =
      Real.sqrt (continuousLocationTotalPopulation weights) := by
  classical
  rw [Seminorm.primalDualOperatorNorm_eq_sSup_dualPairing]
  change
    sSup ((fun xu : E × PiLp 2 (fun _ : ι ↦ E) ↦ smoothingMapPiLp E weights xu.1 xu.2) ''
      Set.prod {x : E | ‖x‖ ≤ 1} {u : PiLp 2 (fun _ : ι ↦ E) | dualTupleSeminorm E weights u ≤ 1}) =
      Real.sqrt (continuousLocationTotalPopulation weights)
  by_cases hι : IsEmpty ι
  · have huniv : (Finset.univ : Finset ι) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ (hι.false j).elim
    have himage :
        ((fun xu : E × PiLp 2 (fun _ : ι ↦ E) ↦ smoothingMapPiLp E weights xu.1 xu.2) ''
          Set.prod {x : E | ‖x‖ ≤ 1}
            {u : PiLp 2 (fun _ : ι ↦ E) | dualTupleSeminorm E weights u ≤ 1}) = {0} := by
      ext y
      constructor
      · intro hy
        rcases hy with ⟨⟨x, u⟩, hxu, rfl⟩
        change smoothingMapPiLp E weights x u = 0
        rw [smoothingMapPiLp_apply]
        simp [huniv]
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        refine ⟨(0, 0), ?_, ?_⟩
        · exact ⟨by simp, by simp⟩
        · change smoothingMapPiLp E weights 0 0 = 0
          rw [smoothingMapPiLp_apply]
          simp
    have hP0 : continuousLocationTotalPopulation weights = 0 := by
      simp [continuousLocationTotalPopulation_def, huniv]
    rw [himage, csSup_singleton, hP0]
    simp
  · have indices := not_isEmpty_iff.mp hι
    let S : Set ℝ :=
      ((fun xu : E × PiLp 2 (fun _ : ι ↦ E) ↦ smoothingMapPiLp E weights xu.1 xu.2) ''
        Set.prod {x : E | ‖x‖ ≤ 1}
          {u : PiLp 2 (fun _ : ι ↦ E) | dualTupleSeminorm E weights u ≤ 1})
    have hS_nonempty : S.Nonempty := by
      refine ⟨0, ?_⟩
      refine ⟨(0, 0), ?_, ?_⟩
      · exact ⟨by simp, by simp⟩
      · change smoothingMapPiLp E weights 0 0 = 0
        rw [smoothingMapPiLp_apply]
        simp
    have hUpper :
        ∀ y ∈ S, y ≤ Real.sqrt (continuousLocationTotalPopulation weights) := by
      intro y hy
      rcases hy with ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      have hx' : ‖x‖ ≤ 1 := hx
      have hu' : dualTupleSeminorm E weights u ≤ 1 := hu
      have hdu_nonneg : 0 ≤ dualTupleSeminorm E weights u := by
        exact apply_nonneg _ _
      have hmul :
          ‖x‖ * dualTupleSeminorm E weights u ≤ 1 := by
        simpa using mul_le_mul hx' hu' hdu_nonneg zero_le_one
      have hsqrt_nonneg : 0 ≤ Real.sqrt (continuousLocationTotalPopulation weights) :=
        Real.sqrt_nonneg _
      calc
        smoothingMapPiLp E weights x u
            = ∑ j, (weights j : ℝ) * inner ℝ (u j) x := by
                rw [smoothingMapPiLp_apply]
        _ ≤ Real.sqrt (continuousLocationTotalPopulation weights) * ‖x‖ *
              dualTupleSeminorm E weights u :=
            pairing_le_sqrt_total_mul_norm_mul_seminorm weights x u
        _ = Real.sqrt (continuousLocationTotalPopulation weights) *
              (‖x‖ * dualTupleSeminorm E weights u) := by
              ring
        _ ≤ Real.sqrt (continuousLocationTotalPopulation weights) * 1 :=
            mul_le_mul_of_nonneg_left hmul hsqrt_nonneg
        _ = Real.sqrt (continuousLocationTotalPopulation weights) := by ring
    obtain ⟨x0, hx0⟩ := exists_ne (0 : E)
    let e : E := (‖x0‖⁻¹ : ℝ) • x0
    have he_norm : ‖e‖ = 1 := by
      simpa [e] using (norm_smul_inv_norm (𝕜 := ℝ) (x := x0) hx0)
    let uStar : ι → E :=
      fun _ ↦ ((Real.sqrt (continuousLocationTotalPopulation weights))⁻¹ : ℝ) • e
    have hwitness := constant_unit_witness (indices := indices) weights he_norm
    rcases hwitness with ⟨huStar_norm, huStar_pair⟩
    have huStar_ball :
        dualTupleSeminorm E weights (WithLp.toLp 2 uStar) ≤ 1 := by
      rw [dualTupleSeminorm_apply]
      exact le_of_eq huStar_norm
    have hvalue :
        smoothingMapPiLp E weights e (WithLp.toLp 2 uStar) =
          Real.sqrt (continuousLocationTotalPopulation weights) := by
      rw [smoothingMapPiLp_apply]
      simpa [uStar] using huStar_pair
    have hwitness_mem :
        Real.sqrt (continuousLocationTotalPopulation weights) ∈ S := by
      refine ⟨(e, WithLp.toLp 2 uStar), ?_, ?_⟩
      refine ⟨by simpa [he_norm], huStar_ball⟩
      simpa using hvalue
    have hS_bdd : BddAbove S := ⟨Real.sqrt (continuousLocationTotalPopulation weights), hUpper⟩
    have hsSup :
        sSup S = Real.sqrt (continuousLocationTotalPopulation weights) := by
      refine le_antisymm ?_ ?_
      · exact csSup_le hS_nonempty hUpper
      · exact le_csSup hS_bdd hwitness_mem
    simpa [S] using hsSup

/-- For finitely many positive weights and a nontrivial finite-dimensional real inner-product space,
the supremum of the signed weighted pairing over the ambient and weighted tuple unit spheres is
the square root of the total population weight. -/
theorem sSup_pairing_unitSpheres_eq_sqrt_totalPopulation
    [FiniteDimensional ℝ E] [Nontrivial E] (weights : ContinuousLocationWeights ι) :
    sSup ((fun xu : E × (ι → E) ↦ ∑ j, (weights j : ℝ) * inner ℝ (xu.2 j) xu.1) ''
      Set.prod (sphere (0 : E) 1) {u | continuousLocationDualTupleNorm E weights u = 1}) =
      Real.sqrt (continuousLocationTotalPopulation weights) := by
  classical
  by_cases hι : IsEmpty ι
  · have huniv : (Finset.univ : Finset ι) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ (hι.false j).elim
    have hdual_empty : {u | continuousLocationDualTupleNorm E weights u = 1} = (∅ : Set (ι → E)) := by
      ext u
      simp [continuousLocationDualTupleNorm_def, huniv]
    rw [hdual_empty]
    have hprod_empty :
        Set.prod (sphere (0 : E) 1) (∅ : Set (ι → E)) = (∅ : Set (E × (ι → E))) := by
      ext xu
      constructor
      · intro h
        exact h.2
      · intro h
        exact False.elim h
    have himage :
        ((fun xu : E × (ι → E) ↦ ∑ j, (weights j : ℝ) * inner ℝ (xu.2 j) xu.1) ''
          Set.prod (sphere (0 : E) 1) (∅ : Set (ι → E))) = (∅ : Set ℝ) := by
      rw [hprod_empty, Set.image_empty]
    have hP0 : continuousLocationTotalPopulation weights = 0 := by
      simp [continuousLocationTotalPopulation_def, huniv]
    rw [himage, Real.sSup_empty, hP0]
    simp
  · have indices := not_isEmpty_iff.mp hι
    let S : Set ℝ :=
      ((fun xu : E × (ι → E) ↦ ∑ j, (weights j : ℝ) * inner ℝ (xu.2 j) xu.1) ''
        Set.prod (sphere (0 : E) 1) {u | continuousLocationDualTupleNorm E weights u = 1})
    obtain ⟨x0, hx0⟩ := exists_ne (0 : E)
    let e : E := (‖x0‖⁻¹ : ℝ) • x0
    have he_norm : ‖e‖ = 1 := by
      simpa [e] using (norm_smul_inv_norm (𝕜 := ℝ) (x := x0) hx0)
    have he_mem : e ∈ sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero, he_norm]
    let uStar : ι → E :=
      fun _ ↦ ((Real.sqrt (continuousLocationTotalPopulation weights))⁻¹ : ℝ) • e
    have hwitness := constant_unit_witness (indices := indices) weights he_norm
    rcases hwitness with ⟨huStar_norm, huStar_pair⟩
    have hS_nonempty : S.Nonempty := by
      refine ⟨Real.sqrt (continuousLocationTotalPopulation weights), ?_⟩
      refine ⟨(e, uStar), ?_, ?_⟩
      · exact ⟨he_mem, huStar_norm⟩
      · simpa [S, uStar] using huStar_pair
    have hUpper :
        ∀ y ∈ S, y ≤ Real.sqrt (continuousLocationTotalPopulation weights) := by
      intro y hy
      rcases hy with ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      have hx_norm : ‖x‖ = 1 := by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hx
        exact hx
      have hu_seminorm :
          dualTupleSeminorm E weights (WithLp.toLp 2 u) = 1 := by
        simpa [dualTupleSeminorm_apply] using hu
      calc
        ∑ j, (weights j : ℝ) * inner ℝ (u j) x
            = smoothingMapPiLp E weights x (WithLp.toLp 2 u) := by
                symm
                rw [smoothingMapPiLp_apply]
        _ = ∑ j, (weights j : ℝ) * inner ℝ ((WithLp.toLp 2 u) j) x := by
            rw [smoothingMapPiLp_apply]
        _ ≤ Real.sqrt (continuousLocationTotalPopulation weights) * ‖x‖ *
              dualTupleSeminorm E weights (WithLp.toLp 2 u) := by
            exact pairing_le_sqrt_total_mul_norm_mul_seminorm weights x
              (WithLp.toLp 2 u)
        _ = Real.sqrt (continuousLocationTotalPopulation weights) := by
            rw [hx_norm, hu_seminorm]
            ring
    have hwitness_mem :
        Real.sqrt (continuousLocationTotalPopulation weights) ∈ S := by
      refine ⟨(e, uStar), ?_, ?_⟩
      · exact ⟨he_mem, huStar_norm⟩
      · simpa [uStar] using huStar_pair
    have hS_bdd : BddAbove S := ⟨Real.sqrt (continuousLocationTotalPopulation weights), hUpper⟩
    refine le_antisymm ?_ ?_
    · exact csSup_le hS_nonempty hUpper
    · exact le_csSup hS_bdd hwitness_mem

end Geometry

end ContinuousLocation
