/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Optimization.BregmanFDeriv
public import ReasLib.Analysis.Convex.StandardSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.FDeriv.Add
import ReasLib.Analysis.Convex.MulLog
import Mathlib.Tactic.Ring

public import ReasLib.Analysis.InnerProductSpace.StdSimplex
public import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy
public import ReasLib.Analysis.Optimization.Bregman
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Convex.StrongConvexity

/-!
# Negative entropy and Bregman distance

At a point with strictly positive coordinates, the gradient of negative entropy has
components `log (x i) + 1`. On the probability simplex, the associated Bregman distance
from a strictly positive base point is the Kullback–Leibler divergence, including
when some coordinates of the target vanish. It bounds half the squared ℓ¹ distance
from below. At the uniform base point in positive dimension `n`, it is at most `log n`.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 9.
-/

public section

open scoped BigOperators

namespace ReasLib

/-- Fréchet derivative of the entropy sum `∑ i, x i * log(x i)` at a positive point. -/
lemma fderiv_entropySum (n : ℕ) (z : Fin n → ℝ) (hz_pos : ∀ i, 0 < z i) :
    fderiv ℝ (fun x : Fin n → ℝ => ∑ i, x i * Real.log (x i)) z =
      ∑ i : Fin n,
        (Real.log (z i) + 1) •
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i) := by
  classical
  have hcoord :
      ∀ i : Fin n,
        HasFDerivAt (fun x : Fin n → ℝ => x i * Real.log (x i))
          ((Real.log (z i) + 1) •
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i)) z := by
    intro i
    have heval :
        HasFDerivAt (fun x : Fin n → ℝ => x i)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i) z := by
      exact ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i)
    have hscalar :
        HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log (z i) + 1) (z i) := by
      exact Real.hasDerivAt_mul_log (ne_of_gt (hz_pos i))
    exact HasDerivAt.comp_hasFDerivAt (x := z) hscalar heval
  have hsum :
      HasFDerivAt (fun x : Fin n → ℝ => ∑ i : Fin n, x i * Real.log (x i))
        (∑ i : Fin n,
          (Real.log (z i) + 1) •
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i)) z := by
    exact HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hcoord i)
  exact hsum.fderiv

/-- For the potential log n + ∑ i, x i * log (x i) on the simplex, the Bregman divergence
from a strictly positive base point equals the KL divergence, including when some target
coordinates vanish. -/
lemma bregmanDivergence_entropy_eq_kl (n : ℕ) (z : standardSimplex ℝ (Fin n))
    (x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) (hz_pos : ∀ i, 0 < z.1 i) :
    let d : (Fin n → ℝ) → ℝ :=
      fun y => Real.log (n : ℝ) + ∑ i, y i * Real.log (y i)
    bregmanDivergence d z x = ∑ i, x i * Real.log (x i / z.1 i) := by
  classical
  intro d
  have hsum : ∑ i, x i = (1 : ℝ) := hx.2
  have hzsum : ∑ i, z.1 i = (1 : ℝ) := z.property.2
  have hderiv_sum :
      fderiv ℝ (fun y : Fin n → ℝ => ∑ i, y i * Real.log (y i)) z.1 =
        ∑ i : Fin n,
          (Real.log (z.1 i) + 1) •
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i) := by
    simpa using fderiv_entropySum (n := n) (z := z.1) hz_pos
  have hderiv :
      fderiv ℝ d z.1 =
        ∑ i : Fin n,
          (Real.log (z.1 i) + 1) •
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ => ℝ) i) := by
    have hconst :
        fderiv ℝ (fun y : Fin n → ℝ => Real.log (n : ℝ) + ∑ i, y i * Real.log (y i)) z.1 =
          fderiv ℝ (fun y : Fin n → ℝ => ∑ i, y i * Real.log (y i)) z.1 := by
      simp
    calc
      fderiv ℝ d z.1 =
          fderiv ℝ (fun y : Fin n → ℝ => ∑ i, y i * Real.log (y i)) z.1 := by
            simp [d]
      _ =
          ∑ i : Fin n, (Real.log (z.1 i) + 1) • (ContinuousLinearMap.proj i) := hderiv_sum
  have hpair :
      (fderiv ℝ d z.1) (x - z.1) =
        ∑ i : Fin n, (Real.log (z.1 i) + 1) * (x i - z.1 i) := by
    simp [hderiv, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum_log :
      ∑ i : Fin n, x i * Real.log (x i / z.1 i) =
        (∑ i : Fin n, x i * Real.log (x i)) - ∑ i : Fin n, x i * Real.log (z.1 i) := by
    have hz_ne : ∀ i, z.1 i ≠ 0 := fun i => ne_of_gt (hz_pos i)
    calc
      ∑ i : Fin n, x i * Real.log (x i / z.1 i) =
          ∑ i : Fin n, (x i * Real.log (x i) - x i * Real.log (z.1 i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hxi : x i = 0
            · simp [hxi]
            · exact Real.mul_log_div_eq_sub (z.1 i) (x i) (hz_ne i)
      _ =
          (∑ i : Fin n, x i * Real.log (x i)) - ∑ i : Fin n, x i * Real.log (z.1 i) := by
            simp [Finset.sum_sub_distrib]
  have hlinx :
      ∑ i : Fin n, (Real.log (z.1 i) + 1) * x i =
        (∑ i : Fin n, x i * Real.log (z.1 i)) + ∑ i : Fin n, x i := by
    calc
      ∑ i : Fin n, (Real.log (z.1 i) + 1) * x i =
          ∑ i : Fin n, (Real.log (z.1 i) * x i + x i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ =
          (∑ i : Fin n, Real.log (z.1 i) * x i) + ∑ i : Fin n, x i := by
            simp [Finset.sum_add_distrib]
      _ =
          (∑ i : Fin n, x i * Real.log (z.1 i)) + ∑ i : Fin n, x i := by
            simp [mul_comm]
  have hlinz :
      ∑ i : Fin n, (Real.log (z.1 i) + 1) * z.1 i =
        (∑ i : Fin n, z.1 i * Real.log (z.1 i)) + ∑ i : Fin n, z.1 i := by
    calc
      ∑ i : Fin n, (Real.log (z.1 i) + 1) * z.1 i =
          ∑ i : Fin n, (Real.log (z.1 i) * z.1 i + z.1 i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ =
          (∑ i : Fin n, Real.log (z.1 i) * z.1 i) + ∑ i : Fin n, z.1 i := by
            simp [Finset.sum_add_distrib]
      _ =
          (∑ i : Fin n, z.1 i * Real.log (z.1 i)) + ∑ i : Fin n, z.1 i := by
            simp [mul_comm]
  calc
    bregmanDivergence d z x =
        d x - d z.1 - (fderiv ℝ d z.1) (x - z.1) := by
          exact bregmanDivergence_eq_sub_fderiv d z x
    _ =
        d x - d z.1 - ∑ i : Fin n, (Real.log (z.1 i) + 1) * (x i - z.1 i) := by
          rw [hpair]
    _ =
        (Real.log (n : ℝ) + ∑ i, x i * Real.log (x i)) -
            (Real.log (n : ℝ) + ∑ i, z.1 i * Real.log (z.1 i)) -
          ∑ i : Fin n, (Real.log (z.1 i) + 1) * (x i - z.1 i) := by
          simp [d]
    _ =
        (∑ i, x i * Real.log (x i)) - (∑ i, z.1 i * Real.log (z.1 i)) -
          ∑ i : Fin n, (Real.log (z.1 i) + 1) * (x i - z.1 i) := by
          ring
    _ =
        (∑ i, x i * Real.log (x i)) - (∑ i, z.1 i * Real.log (z.1 i)) -
          ((∑ i, (Real.log (z.1 i) + 1) * x i) -
            ∑ i, (Real.log (z.1 i) + 1) * z.1 i) := by
          simp [mul_sub, Finset.sum_sub_distrib]
    _ =
        (∑ i, x i * Real.log (x i)) - (∑ i, z.1 i * Real.log (z.1 i)) -
            (∑ i, (Real.log (z.1 i) + 1) * x i) +
          ∑ i, (Real.log (z.1 i) + 1) * z.1 i := by
          ring
    _ =
        (∑ i, x i * Real.log (x i)) - (∑ i, z.1 i * Real.log (z.1 i)) -
            ((∑ i, x i * Real.log (z.1 i)) + ∑ i, x i) +
          ((∑ i, z.1 i * Real.log (z.1 i)) + ∑ i, z.1 i) := by
          simp [hlinx, hlinz]
    _ =
        (∑ i, x i * Real.log (x i)) - ∑ i, x i * Real.log (z.1 i) -
          (∑ i, x i) + ∑ i, z.1 i := by
          ring
    _ = (∑ i, x i * Real.log (x i)) - ∑ i, x i * Real.log (z.1 i) := by
          simp [hsum, hzsum]
    _ = ∑ i, x i * Real.log (x i / z.1 i) := by
          simpa using hsum_log.symm

end ReasLib

noncomputable section

open WithLp (toLp)
open scoped Gradient
open Filter Set Topology

variable {n : ℕ}

namespace ReasLib

/-- The Euclidean pairing of a coordinate vector with an ambient vector is the coordinate sum. -/
private lemma entropyInner_toLp_eq_sum_mul (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (WithLp.toLp 2 a) y = ∑ i, a i * y i := by
  -- Rewrite the Euclidean inner product in coordinates and commute the scalar factors.
  simpa [dotProduct, mul_comm] using
    (EuclideanSpace.inner_toLp_toLp a y.ofLp)

/-- The Euclidean Riesz map sends a coordinate vector to the corresponding weighted
sum of coordinate projections. -/
private lemma entropyToDual_toLp_eq_sum_proj (a : Fin n → ℝ) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 a) =
      ∑ i, a i •
        (show (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ from EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) := by
  -- Compare the two linear functionals by evaluating both on an arbitrary vector.
  ext y
  calc
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 a)) y
        = inner ℝ (WithLp.toLp 2 a) y := by
            simp
    _ = ∑ i, a i * y i := entropyInner_toLp_eq_sum_mul (a := a) (y := y)
    _ =
        (∑ i, a i •
          (show (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ from EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i)) y := by
          simp

/-- Coercion from the reals to the extended reals preserves finite sums. -/
private lemma ereal_coe_finset_sum (s : Finset (Fin n)) (r : Fin n → ℝ) :
    ((s.sum fun i ↦ r i : ℝ) : EReal) = s.sum fun i ↦ (((r i : ℝ)) : EReal) := by
  -- Induct on the finite index set so each step uses only `EReal.coe_add`.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s hi hs
    simp [Finset.sum_insert, hi, hs, EReal.coe_add]

/-- On the nonnegative orthant, extended-real negative entropy is the coercion of the real
coordinate entropy sum. -/
private lemma negativeEntropyFunction_eq_coe_sum_mul_log_of_nonneg
    (x : EuclideanSpace ℝ (Fin n)) (hx_nonneg : ∀ i, 0 ≤ x i) :
    negative_entropy_function n x = (((∑ i, x i * Real.log (x i) : ℝ)) : EReal) := by
  -- First normalize each scalar branch to `x_i * log x_i`.
  rw [negative_entropy_function_apply]
  calc
    ∑ i, negative_entropy_scalar (x i) = ∑ i, (((x i * Real.log (x i) : ℝ)) : EReal) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [negative_entropy_scalar_of_nonneg (hx_nonneg i)]
    -- Then commute the finite sum with the `ℝ → EReal` coercion.
    _ = (((∑ i, x i * Real.log (x i) : ℝ)) : EReal) := by
      symm
      simpa using
        ereal_coe_finset_sum (s := (Finset.univ : Finset (Fin n)))
          (r := fun i ↦ x i * Real.log (x i))

/-- On the nonnegative orthant, the real part of negative entropy is the coordinate sum
`∑ i, x i * log (x i)`. -/
lemma negativeEntropyToReal_eq_sum_mul_log_of_nonneg
    (x : EuclideanSpace ℝ (Fin n)) (hx_nonneg : ∀ i, 0 ≤ x i) :
    (negative_entropy_function n x).toReal = ∑ i, x i * Real.log (x i) := by
  rw [negativeEntropyFunction_eq_coe_sum_mul_log_of_nonneg (x := x) hx_nonneg]
  simp

/-- Strict positivity of all Euclidean coordinates persists in a neighborhood. -/
private lemma entropyEventually_pos_coords_of_pos
    (x : EuclideanSpace ℝ (Fin n)) (hx_pos : ∀ i, 0 < x i) :
    ∀ᶠ z : (EuclideanSpace ℝ (Fin n)) in nhds x, ∀ i : Fin n, 0 < z i := by
  -- Intersect the coordinatewise positive neighborhoods coming from continuity of each projection.
  have hall :
      ∀ᶠ z : (EuclideanSpace ℝ (Fin n)) in nhds x, ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < z i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hcont :
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) x := by
      exact
        (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin n ↦ ℝ) i).continuousAt
    exact
      (hcont.eventually (Ioi_mem_nhds (hx_pos i))).mono fun z hz ↦ hz
  simpa using hall

/-- The derivative of the Euclidean coordinate entropy sum at a positive point is the
Riesz functional with coordinates `log (x i) + 1`. -/
private lemma hasFDerivAt_euclideanEntropySum_of_pos
    (x : EuclideanSpace ℝ (Fin n)) (hx_pos : ∀ i, 0 < x i) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i, z i * Real.log (z i))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 (fun i ↦ Real.log (x i) + 1))) x := by
  let proj : Fin n → (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    fun i ↦ (show (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ from EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i)
  have hsum :
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i, z i * Real.log (z i))
        (∑ i, (Real.log (x i) + 1) • proj i) x := by
    -- Differentiate each coordinate entropy term and sum the resulting linear maps.
    simpa [proj] using
      (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i hi ↦ by
        have hcoord :
            HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
              (show (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ from EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) x := by
          simpa using PiLp.hasFDerivAt_apply 2 x i
        have hscalar :
            HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log (x i) + 1) (x i) := by
          simpa using Real.hasDerivAt_mul_log (hx_pos i).ne'
        simpa [Function.comp, proj] using! hscalar.comp_hasFDerivAt x hcoord)
  -- Finally rewrite the summed coordinate functional as the Riesz image of the gradient vector.
  simpa [proj, entropyToDual_toLp_eq_sum_proj] using hsum

/-- At a point with strictly positive coordinates, the Euclidean gradient of the real part
of orthant negative entropy has coordinates `log (x i) + 1`. -/
lemma gradient_negativeEntropyToReal_apply
    (x : EuclideanSpace ℝ (Fin n)) (hx_pos : ∀ i, 0 < x i) (i : Fin n) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal) x i = Real.log (x i) + 1 := by
  let entropySum : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ j, z j * Real.log (z j)
  have hsum :
      HasFDerivAt entropySum
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 (fun j ↦ Real.log (x j) + 1))) x :=
    hasFDerivAt_euclideanEntropySum_of_pos (x := x) hx_pos
  have hEq :
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal) =ᶠ[nhds x] entropySum := by
    -- Near a strictly positive base point, the extended-real entropy equals the coordinate entropy sum.
    filter_upwards [entropyEventually_pos_coords_of_pos (x := x) hx_pos] with z hz
    have hz_nonneg : ∀ j, 0 ≤ z j := fun j ↦ le_of_lt (hz j)
    simpa [entropySum] using
      negativeEntropyToReal_eq_sum_mul_log_of_nonneg (x := z) hz_nonneg
  have hgrad :
      HasGradientAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal)
        (WithLp.toLp 2 (fun j ↦ Real.log (x j) + 1)) x := by
    -- Transfer the derivative across the eventual equality and read it as a gradient.
    simpa using (hsum.congr_of_eventuallyEq hEq).hasGradientAt
  -- Read off the `i`th coordinate of the gradient vector.
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hgrad.gradient

/-- The negative-entropy Bregman distance from a positive base point is the difference of
real entropy values minus the coordinate pairing with the base gradient. -/
private lemma negativeEntropyBregman_eq_entropyGradientForm
    (x y : EuclideanSpace ℝ (Fin n)) (hy_pos : ∀ i, 0 < y i) :
    B[negative_entropy_function n] x y =
      (negative_entropy_function n x).toReal -
        (negative_entropy_function n y).toReal -
        ∑ i, (Real.log (y i) + 1) * (x i - y i) := by
  have hgrad :
      ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal) y =
        WithLp.toLp 2 (fun i ↦ Real.log (y i) + 1) := by
    ext i
    simpa using gradient_negativeEntropyToReal_apply (x := y) hy_pos i
  -- Unfold the Bregman distance and rewrite the inner product in coordinates.
  rw [bregmanDistance_def, hgrad, entropyInner_toLp_eq_sum_mul]
  simp

/-- For two points of the Euclidean simplex, the negative-entropy Bregman distance from a
strictly positive base point is the Kullback–Leibler divergence. The target may have zero
coordinates. -/
lemma negativeEntropyBregman_eq_kl_of_memSimplex
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ toLp 2 '' standardSimplex ℝ (Fin n)) (hy : y ∈ toLp 2 '' standardSimplex ℝ (Fin n)) (hy_pos : ∀ i, 0 < y i) :
    B[negative_entropy_function n] x y = ∑ i, x i * Real.log (x i / y i) := by
  have hx_simplex := memDelta_iff_ofLp_mem_stdSimplex.mp hx
  have hy_simplex := memDelta_iff_ofLp_mem_stdSimplex.mp hy
  have hterm (i : Fin n) :
      x i * Real.log (x i) - y i * Real.log (y i) -
          (Real.log (y i) + 1) * (x i - y i) =
        x i * Real.log (x i / y i) + y i - x i := by
    by_cases hxi : x i = 0
    · simp [hxi]
      ring
    · rw [Real.log_div hxi (hy_pos i).ne']
      ring
  rw [negativeEntropyBregman_eq_entropyGradientForm x y hy_pos,
    negativeEntropyToReal_eq_sum_mul_log_of_nonneg x hx_simplex.1,
    negativeEntropyToReal_eq_sum_mul_log_of_nonneg y hy_simplex.1,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hy_simplex.2, hx_simplex.2]
  ring

/-- The linear functional with coordinates `log (y_i) + 1` on the `ℓ₁`
simplex model. -/
private def entropySupportFunctional (y : Fin n → ℝ) : Module.Dual ℝ (WithLp 1 (Fin n → ℝ)) :=
  ∑ i, (Real.log (y i) + 1) •
    (PiLp.proj 1 (fun _ : Fin n ↦ ℝ) i : (WithLp 1 (Fin n → ℝ)) →L[ℝ] ℝ)

/-- The effective domain of `z ↦ negative_entropy_on_stdSimplex n z.ofLp`
in the ℓ₁ coordinate model is exactly the preimage of the standard simplex under coordinate extraction. -/
private lemma memEffectiveDomainNegativeEntropyIff {z : WithLp 1 (Fin n → ℝ)} :
    z ∈ effective_domain (fun w : WithLp 1 (Fin n → ℝ) ↦ negative_entropy_on_stdSimplex n w.ofLp) ↔ z ∈ ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) ⁻¹' standardSimplex ℝ (Fin n)) := by
  change negative_entropy_on_stdSimplex n z.ofLp < ⊤ ↔ z.ofLp ∈ standardSimplex ℝ (Fin n)
  by_cases hz : z.ofLp ∈ standardSimplex ℝ (Fin n) <;>
    simp [negative_entropy_on_stdSimplex, hz]

/-- The entropy support functional pairs its logarithmic coordinates with the input vector. -/
private lemma entropySupportFunctional_apply (y : Fin n → ℝ) (z : WithLp 1 (Fin n → ℝ)) :
    entropySupportFunctional (n := n) y z =
      ∑ i, (Real.log (y i) + 1) * z.ofLp i := by
  -- Expand the coordinate functional once and simplify the projection evaluations.
  simp [entropySupportFunctional]

/-- The scalar entropy `u log u` lies above its tangent line at every
positive base point. -/
private lemma entropyScalar_support
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    v * Real.log v + (Real.log v + 1) * (u - v) ≤ u * Real.log u := by
  by_cases hu_zero : u = 0
  · -- The zero endpoint contributes no entropy, so only the negative tangent intercept remains.
    subst hu_zero
    have hleft : v * Real.log v + (Real.log v + 1) * (0 - v) = -v := by
      ring_nf
    rw [hleft]
    linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu_zero)
    have hratio :
        1 - (u / v)⁻¹ ≤ Real.log (u / v) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hu_pos hv)
    have hmul :
        u * (1 - (u / v)⁻¹) ≤ u * Real.log (u / v) := by
      exact mul_le_mul_of_nonneg_left hratio hu
    have hleft : u * (1 - (u / v)⁻¹) = u - v := by
      field_simp [hu_pos.ne', hv.ne']
    have hright : u * Real.log (u / v) = u * Real.log u - u * Real.log v := by
      rw [Real.log_div hu_pos.ne' hv.ne']
      ring
    -- Rewrite the logarithmic ratio inequality back to the tangent-line form.
    rw [hleft, hright] at hmul
    linarith

/-- At a strictly positive simplex point, the coordinate entropy tangent
defines a subgradient on the `ℓ₁` simplex model. -/
private lemma entropySupportFunctional_mem_subdifferential
    {y : WithLp 1 (Fin n → ℝ)} (hy : y ∈ ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) ⁻¹' standardSimplex ℝ (Fin n))) (hy_pos : ∀ i, 0 < y.ofLp i) :
    entropySupportFunctional (n := n) y.ofLp ∈
      subdifferential (fun z : WithLp 1 (Fin n → ℝ) ↦ negative_entropy_on_stdSimplex n z.ofLp) y := by
  have hy_simplex : y.ofLp ∈ standardSimplex ℝ (Fin n) := by
    simpa [Set.mem_preimage] using hy
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  constructor
  · -- The simplex branch is exactly the effective domain of the entropy extension.
    exact (memEffectiveDomainNegativeEntropyIff (n := n)).2 hy
  · intro z hz
    have hz_simplex : z.ofLp ∈ standardSimplex ℝ (Fin n) := by
      simpa [Set.mem_preimage] using
        (memEffectiveDomainNegativeEntropyIff (n := n) (z := z)).1 hz
    have hcoord :
        ∀ i : Fin n,
          y.ofLp i * Real.log (y.ofLp i) +
              (Real.log (y.ofLp i) + 1) * (z.ofLp i - y.ofLp i) ≤
            z.ofLp i * Real.log (z.ofLp i) := by
      intro i
      exact
        entropyScalar_support
          ((mem_Icc_of_mem_standardSimplex hz_simplex i).1)
          (hy_pos i)
    have hsum :
        ∑ i, y.ofLp i * Real.log (y.ofLp i) +
            entropySupportFunctional (n := n) y.ofLp (z - y) ≤
          ∑ i, z.ofLp i * Real.log (z.ofLp i) := by
      calc
        ∑ i, y.ofLp i * Real.log (y.ofLp i) +
            entropySupportFunctional (n := n) y.ofLp (z - y)
            =
              ∑ i,
                (y.ofLp i * Real.log (y.ofLp i) +
                  (Real.log (y.ofLp i) + 1) * (z.ofLp i - y.ofLp i)) := by
                rw [entropySupportFunctional_apply]
                simp [Finset.sum_add_distrib]
        _ ≤ ∑ i, z.ofLp i * Real.log (z.ofLp i) := by
              exact Finset.sum_le_sum fun i _ ↦ hcoord i
    -- Rewrite the extended-real entropy to its simplex branch and package the real inequality in
    -- `EReal`.
    rw [negative_entropy_on_stdSimplex_of_mem hz_simplex]
    rw [negative_entropy_on_stdSimplex_of_mem hy_simplex, ge_iff_le, ← EReal.coe_add]
    exact EReal.coe_le_coe hsum

/-- The simplex negative entropy satisfies the `ℓ₁` lower-support inequality
with the strong-convexity quadratic correction at a positive base point. -/
private lemma negativeEntropyLowerSupport_l1_onSimplex
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ toLp 2 '' standardSimplex ℝ (Fin n)) (hy : y ∈ toLp 2 '' standardSimplex ℝ (Fin n)) (hy_pos : ∀ i, 0 < y i) :
    (negative_entropy_on_stdSimplex n x.ofLp).toReal ≥
      (negative_entropy_on_stdSimplex n y.ofLp).toReal +
        ∑ i, (Real.log (y i) + 1) * (x i - y i) +
        (1 / 2 : ℝ) * ‖toLp 1 (fun i ↦ x i - y i)‖ ^ (2 : ℕ) := by
  let f : (WithLp 1 (Fin n → ℝ)) → EReal := fun z ↦ negative_entropy_on_stdSimplex n z.ofLp
  let x₁ : (WithLp 1 (Fin n → ℝ)) := toLp 1 x.ofLp
  let y₁ : (WithLp 1 (Fin n → ℝ)) := toLp 1 y.ofLp
  have hx_simplex : x.ofLp ∈ standardSimplex ℝ (Fin n) :=
    (memDelta_iff_ofLp_mem_stdSimplex (n := n)).mp hx
  have hy_simplex : y.ofLp ∈ standardSimplex ℝ (Fin n) :=
    (memDelta_iff_ofLp_mem_stdSimplex (n := n)).mp hy
  have hdomain : effective_domain f = ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) ⁻¹' standardSimplex ℝ (Fin n)) := by
    ext z
    simpa [f] using (memEffectiveDomainNegativeEntropyIff (n := n) (z := z))
  have hx₁ : x₁ ∈ effective_domain f := by
    -- Transport the Euclidean simplex point to the canonical `WithLp 1` simplex surface.
    simpa [f, x₁] using (memEffectiveDomainNegativeEntropyIff (n := n) (z := x₁)).2
      (by simpa [Set.mem_preimage, x₁] using hx_simplex)
  have hy₁ : y₁ ∈ effective_domain f := by
    simpa [f, y₁] using (memEffectiveDomainNegativeEntropyIff (n := n) (z := y₁)).2
      (by simpa [Set.mem_preimage, y₁] using hy_simplex)
  have hy₁_simplex : y₁ ∈ ((WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) ⁻¹' standardSimplex ℝ (Fin n)) := by
    simpa [Set.mem_preimage, y₁] using hy_simplex
  have hy₁_pos : ∀ i, 0 < y₁.ofLp i := by
    intro i
    simpa [y₁] using hy_pos i
  have hg :
      entropySupportFunctional (n := n) y.ofLp ∈ subdifferential f y₁ := by
      simpa [f, y₁] using
        (entropySupportFunctional_mem_subdifferential (n := n) hy₁_simplex hy₁_pos)
  have hne_bot : ∀ z : (WithLp 1 (Fin n → ℝ)), f z ≠ ⊥ := by
    intro z
    by_cases hz : z.ofLp ∈ standardSimplex ℝ (Fin n)
    · simp [f, negative_entropy_on_stdSimplex, hz]
    · simp [f, negative_entropy_on_stdSimplex, hz]
  have hstrong :
      StrongConvexOn (effective_domain f) 1 (fun z ↦ (f z).toReal) := by
    -- Use strong convexity on the transported ℓ₁ simplex.
    rw [hdomain]
    simpa [f] using
      (negative_entropy_on_stdSimplex_is_one_strongly_convex_l1 (n := n))
  have hquad :
      f x₁ ≥
        f y₁ +
          ((entropySupportFunctional (n := n) y.ofLp (x₁ - y₁) +
              (1 / 2 : ℝ) * ‖x₁ - y₁‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    exact
      (subgradientQuadraticLowerBound_of_strongConvexOn
        (f := f) (σ := (1 : ℝ)) (hσ := by norm_num) hne_bot hstrong).apply
        y₁ hg x₁ hx₁
  have hquad_real :
      (negative_entropy_on_stdSimplex n x.ofLp).toReal ≥
        (negative_entropy_on_stdSimplex n y.ofLp).toReal +
          (entropySupportFunctional (n := n) y.ofLp (x₁ - y₁) +
            (1 / 2 : ℝ) * ‖x₁ - y₁‖ ^ (2 : ℕ)) := by
    have hquad' :
        ((((negative_entropy_on_stdSimplex n y.ofLp).toReal +
            (entropySupportFunctional (n := n) y.ofLp (x₁ - y₁) +
              (1 / 2 : ℝ) * ‖x₁ - y₁‖ ^ (2 : ℕ)) : ℝ) : EReal)) ≤
          ((((negative_entropy_on_stdSimplex n x.ofLp).toReal : ℝ) : EReal)) := by
      exact ge_iff_le.mp (by simpa [f, x₁, y₁, hx_simplex, hy_simplex, EReal.coe_add,
        negative_entropy_on_stdSimplex] using hquad)
    exact EReal.coe_le_coe_iff.mp hquad'
  -- Rewrite the transported subgradient pairing and norm back on the Euclidean simplex surface.
  calc
    (negative_entropy_on_stdSimplex n x.ofLp).toReal ≥
        (negative_entropy_on_stdSimplex n y.ofLp).toReal +
          (entropySupportFunctional (n := n) y.ofLp (x₁ - y₁) +
            (1 / 2 : ℝ) * ‖x₁ - y₁‖ ^ (2 : ℕ)) := hquad_real
    _ =
        (negative_entropy_on_stdSimplex n y.ofLp).toReal +
          ∑ i, (Real.log (y i) + 1) * (x i - y i) +
          (1 / 2 : ℝ) * ‖toLp 1 (fun i ↦ x i - y i)‖ ^ (2 : ℕ) := by
            have hsupportApply :
                entropySupportFunctional (n := n) y.ofLp (x₁ - y₁) =
                  ∑ i, (Real.log (y i) + 1) * (x i - y i) := by
              rw [entropySupportFunctional_apply]
              rw [← WithLp.toLp_sub (p := (1 : ENNReal)) x.ofLp y.ofLp]
              refine Finset.sum_congr rfl ?_
              intro i hi
              rfl
            have hnorm :
                ‖x₁ - y₁‖ ^ (2 : ℕ) = ‖toLp 1 (fun i ↦ x i - y i)‖ ^ (2 : ℕ) := by
              rw [← WithLp.toLp_sub (p := (1 : ENNReal)) x.ofLp y.ofLp]
              rfl
            rw [hsupportApply, hnorm]
            ring

end ReasLib

/-- For two Euclidean simplex points with a strictly positive base point, negative-entropy
Bregman distance is at least half the squared ℓ₁ displacement. -/
lemma negativeEntropyBregman_ge_halfL1Sq_of_memSimplex
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ toLp 2 '' standardSimplex ℝ (Fin n)) (hy : y ∈ toLp 2 '' standardSimplex ℝ (Fin n)) (hy_pos : ∀ i, 0 < y i) :
    (1 / 2 : ℝ) * ‖toLp 1 (fun i ↦ x i - y i)‖ ^ (2 : ℕ) ≤ B[negative_entropy_function n] x y := by
  have hx_simplex := memDelta_iff_ofLp_mem_stdSimplex.mp hx
  have hy_simplex := memDelta_iff_ofLp_mem_stdSimplex.mp hy
  have hsupport := ReasLib.negativeEntropyLowerSupport_l1_onSimplex hx hy hy_pos
  rw [negative_entropy_on_stdSimplex_toReal_of_mem hx_simplex,
    negative_entropy_on_stdSimplex_toReal_of_mem hy_simplex] at hsupport
  rw [ReasLib.negativeEntropyBregman_eq_entropyGradientForm x y hy_pos,
    ReasLib.negativeEntropyToReal_eq_sum_mul_log_of_nonneg x hx_simplex.1,
    ReasLib.negativeEntropyToReal_eq_sum_mul_log_of_nonneg y hy_simplex.1]
  linarith

/-- On the simplex, the negative-entropy Bregman distance to the uniform point `x⁰ = (1 / n)e`
is bounded by `log n`. The dimension `n` is positive. -/
theorem negative_entropy_bregman_le_log_of_mem_simplex
    (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ toLp 2 '' standardSimplex ℝ (Fin n)) :
    B[negative_entropy_function n] x (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)) ≤ Real.log (n : ℝ) := by
  rcases hx with ⟨x', hx', rfl⟩
  have huniform_mem : (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)) ∈ toLp 2 '' standardSimplex ℝ (Fin n) :=
    (uniform_simplex_point hn).property
  have huniform_pos : ∀ i, 0 < (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)) i := by
    intro i
    rw [coe_uniform_simplex_point hn]
    have hn_real : 0 < (n : ℝ) := by
      exact_mod_cast hn
    positivity
  have hkl :=
    ReasLib.negativeEntropyBregman_eq_kl_of_memSimplex
      (n := n) (x := toLp 2 x') (y := (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
      ⟨x', hx', rfl⟩ huniform_mem huniform_pos
  have hrewrite :
      ∑ i, (toLp 2 x') i * Real.log ((toLp 2 x') i / (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)) i) =
        Real.log (n : ℝ) + ∑ i, x' i * Real.log (x' i) := by
    rw [coe_uniform_simplex_point hn]
    calc
      ∑ i, (toLp 2 x') i * Real.log ((toLp 2 x') i / (toLp 2 (fun _ : Fin n ↦ 1 / (n : ℝ))) i)
          = ∑ i, x' i * Real.log (x' i / (1 / (n : ℝ))) := by
              simp
      _ = ∑ i, (x' i * Real.log (x' i) + x' i * Real.log (n : ℝ)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hxi : x' i = 0
            · simp [hxi]
            · have hn_real_ne : (n : ℝ) ≠ 0 := by
                exact_mod_cast Nat.ne_of_gt hn
              have hlog :
                  Real.log (x' i / (1 / (n : ℝ))) =
                    Real.log (x' i) + Real.log (n : ℝ) := by
                rw [show x' i / (1 / (n : ℝ)) = x' i * (n : ℝ) by field_simp [hn_real_ne]]
                rw [Real.log_mul hxi hn_real_ne]
              rw [hlog]
              ring
      _ = ∑ i, x' i * Real.log (x' i) + ∑ i, x' i * Real.log (n : ℝ) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ i, x' i * Real.log (x' i) + Real.log (n : ℝ) * ∑ i, x' i := by
            congr 1
            calc
              ∑ i, x' i * Real.log (n : ℝ) = ∑ i, Real.log (n : ℝ) * x' i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
              _ = Real.log (n : ℝ) * ∑ i, x' i := by
                    rw [Finset.mul_sum]
      _ = Real.log (n : ℝ) + ∑ i, x' i * Real.log (x' i) := by
            rw [hx'.2]
            ring
  have hentropy_nonpos : ∑ i, x' i * Real.log (x' i) ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro i hi
    exact Real.mul_log_nonpos
      (mem_Icc_of_mem_standardSimplex hx' i).1
      (mem_Icc_of_mem_standardSimplex hx' i).2
  -- Rewrite the KL divergence against the uniform distribution and bound the entropy correction.
  calc
    B[negative_entropy_function n] (toLp 2 x') (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n))
        = ∑ i, (toLp 2 x') i * Real.log ((toLp 2 x') i / (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)) i) := hkl
    _ = Real.log (n : ℝ) + ∑ i, x' i * Real.log (x' i) := hrewrite
    _ ≤ Real.log (n : ℝ) := by
          linarith
