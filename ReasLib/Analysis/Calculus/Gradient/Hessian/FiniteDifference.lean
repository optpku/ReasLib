/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.Analysis.Matrix.OperatorNorm
import ReasLib.Analysis.Calculus.Taylor
import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward finite differences for Hessian matrices

`ReasLib.forwardHessian` approximates each Hessian entry by a four-sample mixed
difference in two standard basis directions, divided by the square of the common step.

For a `C²` function on an open convex domain, assume that the second derivative varies
from its value at the base point by at most `γ` times the distance. If all forward samples
stay in the domain and the step `h` is positive, the entrywise error is at most
`(5 / 3) * γ * h`. The induced ℓ¹ and ℓ∞ matrix norms and the Frobenius norm of the
error satisfy the same bound multiplied by the dimension.
-/

public section

noncomputable section

open EuclideanSpace
open scoped BigOperators

namespace ReasLib

/-- The forward mixed second-difference matrix with common step `h` in the standard
Euclidean basis. Each entry divides the four-sample mixed difference by `h²`. -/
@[expose] def forwardHessian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    (f (x + h • basisFun (Fin n) ℝ i + h • basisFun (Fin n) ℝ j) -
        f (x + h • basisFun (Fin n) ℝ i) -
        f (x + h • basisFun (Fin n) ℝ j) +
        f x) / (h ^ (2 : ℕ))

/-- The `(i,j)` entry of the forward Hessian approximation uses the base point, the two
single forward samples and the mixed forward sample. -/
theorem forwardHessian_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (h : ℝ) (i j : Fin n) :
    forwardHessian f x h i j =
      (f (x + h • basisFun (Fin n) ℝ i + h • basisFun (Fin n) ℝ j) -
          f (x + h • basisFun (Fin n) ℝ i) -
          f (x + h • basisFun (Fin n) ℝ j) +
          f x) / (h ^ (2 : ℕ)) :=
  rfl

variable {n : ℕ}

/-- The Hessian matrix entry evaluates the second iterated Fréchet derivative on the
column and row basis vectors, in that order. -/
private lemma hessian_apply_eq_iteratedFDeriv
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (i j : Fin n) :
    ConvexAnalysis.hessian f x i j =
      (iteratedFDeriv ℝ 2 f x) ![basisFun (Fin n) ℝ j, basisFun (Fin n) ℝ i] := by
  rw [hessianMatrix_apply, real_inner_comm, hessian_apply_inner]

/-- A mixed coordinate step pulls the common scalar `h`
out of both multilinear slots, contributing a factor `h²`. -/
private lemma mixedStep_apply
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (h : ℝ) (i j : Fin n) :
    A ![h • basisFun (Fin n) ℝ i, h • basisFun (Fin n) ℝ j] = h ^ 2 * A ![basisFun (Fin n) ℝ i, basisFun (Fin n) ℝ j] := by
  have hscaled : (![h • basisFun (Fin n) ℝ i, h • basisFun (Fin n) ℝ j] : Fin 2 → EuclideanSpace ℝ (Fin n)) =
      fun k : Fin 2 ↦ (![h, h] : Fin 2 → ℝ) k • (![basisFun (Fin n) ℝ i, basisFun (Fin n) ℝ j] : Fin 2 → EuclideanSpace ℝ (Fin n)) k := by
    ext k
    fin_cases k <;> rfl
  -- Pull the common scalar out of both coordinates at once.
  rw [hscaled]
  simpa [pow_two] using (A.map_smul_univ (![h, h] : Fin 2 → ℝ) (![basisFun (Fin n) ℝ i, basisFun (Fin n) ℝ j] : Fin 2 → EuclideanSpace ℝ (Fin n)))

/-- Expanding the quadratic term on `u + v` yields the two
diagonal contributions and the two mixed contributions. -/
private lemma quadratic_expand
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    A ![u + v, u + v] = A ![u, u] + A ![u, v] + A ![v, u] + A ![v, v] := by
  have hleft :
      (![u + v, u + v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.cons (u + v) (fun _ : Fin 1 ↦ u + v) := by
    ext k
    fin_cases k <;> rfl
  have hu : (![u, u + v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.cons u (fun _ : Fin 1 ↦ u + v) := by
    ext k
    fin_cases k <;> rfl
  have hv : (![v, u + v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.cons v (fun _ : Fin 1 ↦ u + v) := by
    ext k
    fin_cases k <;> rfl
  have hu' : (![u, u + v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.snoc (fun _ : Fin 1 ↦ u) (u + v) := by
    ext k
    fin_cases k <;> rfl
  have huu : (![u, u] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.snoc (fun _ : Fin 1 ↦ u) u := by
    ext k
    fin_cases k <;> rfl
  have huv : (![u, v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.snoc (fun _ : Fin 1 ↦ u) v := by
    ext k
    fin_cases k <;> rfl
  have hv' : (![v, u + v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.snoc (fun _ : Fin 1 ↦ v) (u + v) := by
    ext k
    fin_cases k <;> rfl
  have hvu : (![v, u] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.snoc (fun _ : Fin 1 ↦ v) u := by
    ext k
    fin_cases k <;> rfl
  have hvv : (![v, v] : Fin 2 → EuclideanSpace ℝ (Fin n)) = Fin.snoc (fun _ : Fin 1 ↦ v) v := by
    ext k
    fin_cases k <;> rfl
  -- Expand once in the first coordinate and once in the second coordinate.
  calc
    A ![u + v, u + v] = A ![u, u + v] + A ![v, u + v] := by
      rw [hleft, hu, hv]
      simpa using A.toMultilinearMap.cons_add (m := fun _ : Fin 1 ↦ u + v) (x := u) (y := v)
    _ = (A ![u, u] + A ![u, v]) + (A ![v, u] + A ![v, v]) := by
      rw [hu', huu, huv, hv', hvu, hvv]
      congr 1
      · simpa using A.toMultilinearMap.snoc_add (m := fun _ : Fin 1 ↦ u) (x := u) (y := v)
      · simpa using A.toMultilinearMap.snoc_add (m := fun _ : Fin 1 ↦ v) (x := u) (y := v)
    _ = A ![u, u] + A ![u, v] + A ![v, u] + A ![v, v] := by ring

/-- The mixed quadratic Taylor term is exactly `h²` times the
`(i,j)` Hessian entry. -/
private lemma mixedQuadratic_eq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hC2 : ContDiffAt ℝ 2 f x) (h : ℝ) (i j : Fin n) :
    ((1 / 2 : ℝ) *
        ((iteratedFDeriv ℝ 2 f x) ![
            h • basisFun (Fin n) ℝ i + h • basisFun (Fin n) ℝ j,
            h • basisFun (Fin n) ℝ i + h • basisFun (Fin n) ℝ j] -
          (iteratedFDeriv ℝ 2 f x) ![h • basisFun (Fin n) ℝ i, h • basisFun (Fin n) ℝ i] -
          (iteratedFDeriv ℝ 2 f x) ![h • basisFun (Fin n) ℝ j, h • basisFun (Fin n) ℝ j])) =
      h ^ (2 : ℕ) * ConvexAnalysis.hessian f x i j := by
  let A := iteratedFDeriv ℝ 2 f x
  let ei := basisFun (Fin n) ℝ i
  let ej := basisFun (Fin n) ℝ j
  let u := h • ei
  let v := h • ej
  have hquad := quadratic_expand A u v
  have hsymm := hC2.isSymmSndFDerivAt (n := 2) (by simp)
  have hmix : A ![u, v] = h ^ 2 * ConvexAnalysis.hessian f x i j := by
    -- Normalize the mixed multilinear term to the Hessian entry through symmetry.
    calc
      A ![u, v] = h ^ 2 * A ![ei, ej] := mixedStep_apply A h i j
      _ = h ^ 2 * A ![ej, ei] :=
        congrArg (fun z : ℝ ↦ h ^ 2 * z) (hsymm.iteratedFDeriv_cons (v := ei) (w := ej))
      _ = h ^ 2 * ConvexAnalysis.hessian f x i j := by
        rw [hessian_apply_eq_iteratedFDeriv i j]
  have hmix' : A ![v, u] = h ^ 2 * ConvexAnalysis.hessian f x i j := by
    calc
      A ![v, u] = A ![u, v] := hsymm.iteratedFDeriv_cons (v := v) (w := u)
      _ = h ^ 2 * ConvexAnalysis.hessian f x i j := hmix
  have hcore :
      A ![u + v, u + v] - A ![u, u] - A ![v, v] =
        2 * (h ^ 2 * ConvexAnalysis.hessian f x i j) := by
    rw [hquad, hmix, hmix']
    ring
  change (1 / 2 : ℝ) * (A ![u + v, u + v] - A ![u, u] - A ![v, v]) = _
  -- The `1 / 2` prefactor removes the duplicated mixed contribution.
  rw [hcore]
  ring

/-- Multiplying a forward mixed-difference Hessian error entry by `h²` gives the mixed
Taylor remainder minus the two single-coordinate remainders. -/
private lemma forwardHessian_scaledError_eq
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (_ : IsOpen D)
    (_ : Convex ℝ D)
    (_ : x ∈ D)
    (_ : ContDiffOn ℝ 2 f D)
    (_ :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (_ :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (hC2 : ContDiffAt ℝ 2 f x)
    (_ :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D)
    (i j : Fin n) :
    h ^ (2 : ℕ) * (forwardHessian f x h i j - ConvexAnalysis.hessian f x i j) =
      (f (x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
            h • EuclideanSpace.basisFun (Fin n) ℝ j) - f x -
          fderiv ℝ f x
            (h • EuclideanSpace.basisFun (Fin n) ℝ i +
              h • EuclideanSpace.basisFun (Fin n) ℝ j) -
          (1 / 2 : ℝ) *
            (iteratedFDeriv ℝ 2 f x) ![
              h • EuclideanSpace.basisFun (Fin n) ℝ i +
                h • EuclideanSpace.basisFun (Fin n) ℝ j,
              h • EuclideanSpace.basisFun (Fin n) ℝ i +
                h • EuclideanSpace.basisFun (Fin n) ℝ j]) -
        (f (x + h • EuclideanSpace.basisFun (Fin n) ℝ i) - f x -
          fderiv ℝ f x (h • EuclideanSpace.basisFun (Fin n) ℝ i) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![
            h • EuclideanSpace.basisFun (Fin n) ℝ i,
            h • EuclideanSpace.basisFun (Fin n) ℝ i]) -
        (f (x + h • EuclideanSpace.basisFun (Fin n) ℝ j) - f x -
          fderiv ℝ f x (h • EuclideanSpace.basisFun (Fin n) ℝ j) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![
            h • EuclideanSpace.basisFun (Fin n) ℝ j,
            h • EuclideanSpace.basisFun (Fin n) ℝ j]) := by
  let basis : Fin n → EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ
  -- Expand the finite difference and isolate the quadratic Taylor correction.
  have hquad :=
    mixedQuadratic_eq
      (f := f) (x := x) hC2 h i j
  let a : ℝ := f (x + h • basis i + h • basis j)
  let b : ℝ := f (x + h • basis i)
  let c : ℝ := f (x + h • basis j)
  let d : ℝ := f x
  have hquot :
      h ^ (2 : ℕ) * forwardHessian f x h i j =
        a - b - c + d := by
    -- First abbreviate the four scalar samples so only the `h² / h²` cancellation remains.
    simp [a, b, c, d, basis, forwardHessian]
    field_simp [hh.ne']
  calc
    h ^ (2 : ℕ) * (forwardHessian f x h i j - ConvexAnalysis.hessian f x i j)
        =
          a - b - c + d -
            h ^ (2 : ℕ) * ConvexAnalysis.hessian f x i j := by
          rw [mul_sub, hquot]
    _ =
        (f (x + h • basis i + h • basis j) - f x -
            fderiv ℝ f x (h • basis i + h • basis j) -
            (1 / 2 : ℝ) *
              (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j]) -
          (f (x + h • basis i) - f x -
            fderiv ℝ f x (h • basis i) -
            (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i]) -
        (f (x + h • basis j) - f x -
          fderiv ℝ f x (h • basis j) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j]) := by
          -- The linear terms cancel by additivity and the quadratic terms collapse to the
          -- mixed Hessian entry through the previous helper.
          simp [a, b, c, d, basis, ← hquad, map_add]
          ring

/-- The mixed Taylor remainder minus the two single-coordinate remainders has
absolute value at most `5γh³/3` under the centered Hessian variation bound. -/
private lemma abs_mixedTaylorRemainder_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D)
    (i j : Fin n) :
    |(f (x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j) - f x -
        fderiv ℝ f x
          (h • EuclideanSpace.basisFun (Fin n) ℝ i +
            h • EuclideanSpace.basisFun (Fin n) ℝ j) -
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![
          h • EuclideanSpace.basisFun (Fin n) ℝ i +
            h • EuclideanSpace.basisFun (Fin n) ℝ j,
          h • EuclideanSpace.basisFun (Fin n) ℝ i +
            h • EuclideanSpace.basisFun (Fin n) ℝ j]) -
      (f (x + h • EuclideanSpace.basisFun (Fin n) ℝ i) - f x -
        fderiv ℝ f x (h • EuclideanSpace.basisFun (Fin n) ℝ i) -
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![
          h • EuclideanSpace.basisFun (Fin n) ℝ i,
          h • EuclideanSpace.basisFun (Fin n) ℝ i]) -
      (f (x + h • EuclideanSpace.basisFun (Fin n) ℝ j) - f x -
        fderiv ℝ f x (h • EuclideanSpace.basisFun (Fin n) ℝ j) -
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![
          h • EuclideanSpace.basisFun (Fin n) ℝ j,
          h • EuclideanSpace.basisFun (Fin n) ℝ j])| ≤
      ((5 : ℝ) / 3) * (γ : ℝ) * h ^ (3 : ℕ) := by
  let basis : Fin n → EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ
  let α : ℝ :=
    f (x + (h • basis i + h • basis j)) -
      (f x +
        fderiv ℝ f x (h • basis i + h • basis j) +
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j])
  let β : ℝ :=
    f (x + h • basis i) -
      (f x +
        fderiv ℝ f x (h • basis i) +
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i])
  let η : ℝ :=
    f (x + h • basis j) -
      (f x +
        fderiv ℝ f x (h • basis j) +
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j])
  have he_norm_i : ‖basis i‖ = 1 := by
    simpa [basis] using (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
  have he_norm_j : ‖basis j‖ = 1 := by
    simpa [basis] using (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one j
  have hstep_norm : ‖h • basis i + h • basis j‖ ≤ 2 * h := by
    -- Bound the mixed step by the sum of the two coordinate steps.
    calc
      ‖h • basis i + h • basis j‖ ≤ ‖h • basis i‖ + ‖h • basis j‖ := norm_add_le _ _
      _ = |h| * ‖basis i‖ + |h| * ‖basis j‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ = h + h := by simp [he_norm_i, he_norm_j, abs_of_pos hh]
      _ = 2 * h := by ring
  have hstep_cube : ‖h • basis i + h • basis j‖ ^ (3 : ℕ) ≤ (2 * h) ^ (3 : ℕ) := by
    -- Monotonicity of the cube turns the norm estimate into the cubic estimate.
    exact pow_le_pow_left₀ (norm_nonneg _) hstep_norm 3
  have h_forward_step_mem_basis :
      ∀ k : Fin n, x + h • basis k ∈ D := by
    intro k
    simpa [basis] using h_forward_step_mem k
  have h_mixed_step_mem_basis :
      ∀ k : Fin n, ∀ l : Fin n, x + h • basis k + h • basis l ∈ D := by
    intro k l
    simpa [basis] using h_mixed_step_mem k l
  have hα :
      |α| ≤ ((4 : ℝ) / 3) * (γ : ℝ) * h ^ (3 : ℕ) := by
    -- Apply the basepoint cubic remainder estimate to the mixed step.
    have hα0 :=
      ReasLib.abs_quadraticTaylorError_le_of_hessian_basepoint
        (D := D) (f := f) (x := x) (d := h • basis i + h • basis j) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz
        (show x + (h • basis i + h • basis j) ∈ D by
          simpa [add_assoc] using h_mixed_step_mem_basis i j)
    calc
      |α| ≤ ((γ : ℝ) / 6) * ‖h • basis i + h • basis j‖ ^ (3 : ℕ) := by
        simpa [α, basis]
          using hα0
      _ ≤ ((γ : ℝ) / 6) * (2 * h) ^ (3 : ℕ) := by
        gcongr
      _ = ((4 : ℝ) / 3) * (γ : ℝ) * h ^ (3 : ℕ) := by
        ring
  have hβ :
      |β| ≤ ((γ : ℝ) / 6) * h ^ (3 : ℕ) := by
    -- The single-coordinate remainder is exactly the centered cubic estimate with `‖basisFun (Fin n) ℝ i‖ = 1`.
    have hβ0 :=
      ReasLib.abs_quadraticTaylorError_le_of_hessian_basepoint
        (D := D) (f := f) (x := x) (d := h • basis i) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz (h_forward_step_mem_basis i)
    simpa [β, basis, norm_smul, Real.norm_eq_abs, he_norm_i, abs_of_pos hh, mul_assoc]
      using hβ0
  have hη :
      |η| ≤ ((γ : ℝ) / 6) * h ^ (3 : ℕ) := by
    -- The same estimate handles the `j`-coordinate remainder.
    have hη0 :=
      ReasLib.abs_quadraticTaylorError_le_of_hessian_basepoint
        (D := D) (f := f) (x := x) (d := h • basis j) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz (h_forward_step_mem_basis j)
    simpa [η, basis, norm_smul, Real.norm_eq_abs, he_norm_j, abs_of_pos hh, mul_assoc]
      using hη0
  have hsurface :
      (f (x + h • basis i + h • basis j) - f x -
          fderiv ℝ f x (h • basis i + h • basis j) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j]) -
        (f (x + h • basis i) - f x -
          fderiv ℝ f x (h • basis i) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i]) -
        (f (x + h • basis j) - f x -
          fderiv ℝ f x (h • basis j) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j]) =
      α - β - η := by
    calc
      (f (x + h • basis i + h • basis j) - f x -
            fderiv ℝ f x (h • basis i + h • basis j) -
            (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j]) -
          (f (x + h • basis i) - f x -
            fderiv ℝ f x (h • basis i) -
            (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i]) -
          (f (x + h • basis j) - f x -
            fderiv ℝ f x (h • basis j) -
            (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j])
          =
            (f (x + (h • basis i + h • basis j)) - f x -
                fderiv ℝ f x (h • basis i + h • basis j) -
                (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j]) -
              (f (x + h • basis i) - f x -
                fderiv ℝ f x (h • basis i) -
                (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i]) -
              (f (x + h • basis j) - f x -
                fderiv ℝ f x (h • basis j) -
                (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j]) := by
              simp [add_assoc]
      _ = α - β - η := by
        dsimp [α, β, η]
        ring_nf
  have htriangle : |α - β - η| ≤ |α| + |β| + |η| := by
    -- Use the triangle inequality twice to expose the three Taylor remainders separately.
    have hab : |α - β| ≤ |α| + |β| := by
      simpa [sub_eq_add_neg, abs_neg] using (abs_add_le α (-β))
    calc
      |α - β - η| = |(α + (-β)) + (-η)| := by ring_nf
      _ ≤ |α - β| + |η| := by
        simpa [sub_eq_add_neg, abs_neg] using (abs_add_le (α - β) (-η))
      _ ≤ (|α| + |β|) + |η| := by
        gcongr
      _ = |α| + |β| + |η| := by
        ring
  calc
    |(f (x + h • basis i + h • basis j) - f x -
          fderiv ℝ f x (h • basis i + h • basis j) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j]) -
        (f (x + h • basis i) - f x -
          fderiv ℝ f x (h • basis i) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i]) -
        (f (x + h • basis j) - f x -
          fderiv ℝ f x (h • basis j) -
          (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j])|
        = |α - β - η| := by
          rw [hsurface]
    _ ≤ |α| + |β| + |η| := htriangle
    _ ≤ ((4 : ℝ) / 3) * (γ : ℝ) * h ^ (3 : ℕ) +
          (((γ : ℝ) / 6) * h ^ (3 : ℕ) + ((γ : ℝ) / 6) * h ^ (3 : ℕ)) := by
          nlinarith [hα, hβ, hη]
    _ = ((5 : ℝ) / 3) * (γ : ℝ) * h ^ (3 : ℕ) := by
      ring

/-- Dividing the scaled inequality by the positive factor
`h²` converts the `h³` estimate into the desired `h` estimate. -/
private lemma abs_le_of_scaled_le
    {h : ℝ}
    (hh : 0 < h)
    {z C : ℝ}
    (hz : |h ^ (2 : ℕ) * z| ≤ C * h ^ (3 : ℕ)) :
    |z| ≤ C * h := by
  have hsqpos : 0 < h ^ (2 : ℕ) := pow_pos hh 2
  have hscaled :
      h ^ (2 : ℕ) * |z| ≤ h ^ (2 : ℕ) * (C * h) := by
    -- Rewrite both sides with the same positive factor `h²`.
    have hz' : h ^ (2 : ℕ) * |z| ≤ C * h ^ (3 : ℕ) := by
      rwa [abs_mul, abs_of_pos hsqpos] at hz
    rwa [show C * h ^ (3 : ℕ) = h ^ (2 : ℕ) * (C * h) by ring] at hz'
  exact le_of_mul_le_mul_left hscaled hsqpos

/-- A uniform entrywise bound controls every row `ℓ₁` norm
by multiplying the entry bound with the dimension. -/
private lemma row_l1Norm_le_of_entry_bound
    (E : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (_ : 0 ≤ C)
    (hentry : ∀ i j, |E i j| ≤ C) :
    ∀ i : Fin n, l1Norm (E.row i) ≤ C * n := by
  intro i
  -- Sum the coordinatewise absolute-value bound across the chosen row.
  calc
    l1Norm (E.row i) = ∑ j : Fin n, |E i j| := by
      simp [l1Norm_eq_sum_abs, Matrix.row_apply]
    _ ≤ ∑ _j : Fin n, C := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact hentry i j
    _ = (n : ℝ) * C := by
      simp [Finset.card_univ]
    _ = C * n := by ring

/-- If `f` is `C²` on an open convex set `D` containing `x`, and the second Fréchet
derivative varies from its value at `x` by at most `γ * ‖y - x‖` for `y ∈ D`,
then for a positive step `h` with all single and mixed forward samples in `D`,
the absolute error of each entry of the forward mixed-difference Hessian is at most
`((5 : ℝ) / 3) * γ * h`. -/
theorem abs_forwardHessian_sub_hessian_apply_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D)
    (i j : Fin n) :
    |forwardHessian f x h i j - ConvexAnalysis.hessian f x i j| ≤
      ((5 : ℝ) / 3) * (γ : ℝ) * h := by
  let basis : Fin n → EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ
  let α : ℝ :=
    f (x + h • basis i + h • basis j) - f x -
      fderiv ℝ f x (h • basis i + h • basis j) -
      (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i + h • basis j, h • basis i + h • basis j]
  let β : ℝ :=
    f (x + h • basis i) - f x -
      fderiv ℝ f x (h • basis i) -
      (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis i, h • basis i]
  let η : ℝ :=
    f (x + h • basis j) - f x -
      fderiv ℝ f x (h • basis j) -
      (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f x) ![h • basis j, h • basis j]
  have hC2x : ContDiffAt ℝ 2 f x := hf.contDiffAt (hD_open.mem_nhds hx)
  have hscaled :
      h ^ (2 : ℕ) * (forwardHessian f x h i j - ConvexAnalysis.hessian f x i j) =
        α - β - η := by
    simpa [α, β, η, basis] using
      forwardHessian_scaledError_eq
        (D := D) (f := f) (x := x) (h := h) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
        hC2x h_mixed_step_mem i j
  have hscaled_bound :
      |h ^ (2 : ℕ) * (forwardHessian f x h i j - ConvexAnalysis.hessian f x i j)| ≤
        ((5 : ℝ) / 3) * (γ : ℝ) * h ^ (3 : ℕ) := by
    -- Package the three Taylor remainders into the `5γh³/3` estimate.
    rw [hscaled]
    simpa [α, β, η, basis] using
      abs_mixedTaylorRemainder_le
        (D := D) (f := f) (x := x) (h := h) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
        h_mixed_step_mem i j
  -- Divide the scaled estimate by `h²` to recover the entrywise error bound.
  exact
    abs_le_of_scaled_le
      (h := h) (hh := hh)
      (z := forwardHessian f x h i j - ConvexAnalysis.hessian f x i j)
      (C := ((5 : ℝ) / 3) * (γ : ℝ))
      hscaled_bound

/-- Every row `ℓ₁` norm of the Hessian approximation error is
bounded by the pointwise error constant times the dimension. -/
private lemma row_l1Norm_forwardHessian_sub_hessian_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D) :
    ∀ i : Fin n,
      l1Norm ((forwardHessian f x h - ConvexAnalysis.hessian f x).row i) ≤
        (((5 : ℝ) / 3) * (γ : ℝ) * h) * n := by
  have hC : 0 ≤ ((5 : ℝ) / 3) * (γ : ℝ) * h := by positivity
  -- Package the entrywise bound row by row using the general row-sum helper.
  exact
    row_l1Norm_le_of_entry_bound
      (E := forwardHessian f x h - ConvexAnalysis.hessian f x)
      (((5 : ℝ) / 3) * (γ : ℝ) * h) hC
      (fun i j ↦ by
        simpa [sub_eq_add_neg] using
          abs_forwardHessian_sub_hessian_apply_le
            (D := D) (f := f) (x := x) (h := h) (γ := γ)
            hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
            h_mixed_step_mem i j)

open scoped Matrix.Norms.Elementwise in
/-- If `f` is `C²` on an open convex set `D` containing `x`, and the second Fréchet
derivative varies from its value at `x` by at most `γ * ‖y - x‖` for `y ∈ D`,
then for a positive step `h` with all single and mixed forward samples in `D`,
the maximum absolute entry of the forward mixed-difference Hessian error is at most
`((5 : ℝ) / 3) * γ * h`. -/
theorem maxEntryNorm_forwardHessian_sub_hessian_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D) :
    matrixMaxEntryNorm (forwardHessian f x h - ConvexAnalysis.hessian f x) ≤
      ((5 : ℝ) / 3) * (γ : ℝ) * h := by
  have hC : 0 ≤ ((5 : ℝ) / 3) * (γ : ℝ) * h := by positivity
  -- The elementwise matrix norm is controlled coordinatewise by the entry estimate.
  unfold matrixMaxEntryNorm
  refine (Matrix.norm_le_iff hC).2 ?_
  intro i j
  simpa [Real.norm_eq_abs, sub_eq_add_neg] using
    abs_forwardHessian_sub_hessian_apply_le
      (D := D) (f := f) (x := x) (h := h) (γ := γ)
      hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
      h_mixed_step_mem i j

/-- If `f` is `C²` on an open convex set `D` containing `x`, and the second Fréchet
derivative varies from its value at `x` by at most `γ * ‖y - x‖` for `y ∈ D`,
then for a positive step `h` with all single and mixed forward samples in `D`,
the induced `ℓ₁` norm (maximum absolute column sum) of the forward mixed-difference
Hessian error is at most `((5 : ℝ) / 3) * γ * h * n`. -/
theorem l1OpNorm_forwardHessian_sub_hessian_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D) :
    Matrix.l1OpNorm (forwardHessian f x h - ConvexAnalysis.hessian f x) ≤
      ((5 : ℝ) / 3) * (γ : ℝ) * h * n := by
  let E : Matrix (Fin n) (Fin n) ℝ := forwardHessian f x h - ConvexAnalysis.hessian f x
  have hC : 0 ≤ ((5 : ℝ) / 3) * (γ : ℝ) * h := by positivity
  have hrow :
      ∀ i : Fin n, l1Norm (E.transpose.row i) ≤ (((5 : ℝ) / 3) * (γ : ℝ) * h) * n := by
    -- Apply the general row-sum bound to the transpose using the transposed entry estimate.
    refine row_l1Norm_le_of_entry_bound
      (E := E.transpose) (((5 : ℝ) / 3) * (γ : ℝ) * h) hC ?_
    intro i j
    simpa [E, Matrix.transpose_apply, sub_eq_add_neg] using
      abs_forwardHessian_sub_hessian_apply_le
        (D := D) (f := f) (x := x) (h := h) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
        h_mixed_step_mem j i
  -- Transport the transpose row bounds through the transpose identity for the two operator norms.
  rw [matrixOneNorm_eq_matrixInfinityNorm_transpose]
  exact
    matrixInfinityNorm_le_of_rowVectorOneNorm_le E.transpose
      ((((5 : ℝ) / 3) * (γ : ℝ) * h) * n) (by positivity) hrow

/-- If `f` is `C²` on an open convex set `D` containing `x`, and the second Fréchet
derivative varies from its value at `x` by at most `γ * ‖y - x‖` for `y ∈ D`,
then for a positive step `h` with all single and mixed forward samples in `D`,
the induced `ℓ∞` norm (maximum absolute row sum) of the forward mixed-difference
Hessian error is at most `((5 : ℝ) / 3) * γ * h * n`. -/
theorem linftyOpNorm_forwardHessian_sub_hessian_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D) :
    Matrix.linftyOpNorm (forwardHessian f x h - ConvexAnalysis.hessian f x) ≤
      ((5 : ℝ) / 3) * (γ : ℝ) * h * n := by
  -- Package the rowwise `ℓ₁` bound through the row-sum bound for the induced `ℓ∞` norm.
  exact
    matrixInfinityNorm_le_of_rowVectorOneNorm_le
      (forwardHessian f x h - ConvexAnalysis.hessian f x)
      ((((5 : ℝ) / 3) * (γ : ℝ) * h) * n) (by positivity)
      (row_l1Norm_forwardHessian_sub_hessian_le
        (D := D) (f := f) (x := x) (h := h) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
        h_mixed_step_mem)

/-- If `f` is `C²` on an open convex set `D` containing `x`, and the second Fréchet
derivative varies from its value at `x` by at most `γ * ‖y - x‖` for `y ∈ D`,
then for a positive step `h` with all single and mixed forward samples in `D`,
the Frobenius norm of the forward mixed-difference Hessian error is at most
`((5 : ℝ) / 3) * γ * h * n`. -/
theorem frobeniusNorm_forwardHessian_sub_hessian_le
    {n : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (γ : NNReal)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hf : ContDiffOn ℝ 2 f D)
    (h_hessian_lipschitz :
      ∀ y ∈ D,
        ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f x‖ ≤ (γ : ℝ) * ‖y - x‖)
    (hh : 0 < h)
    (h_forward_step_mem :
      ∀ i : Fin n, x + h • EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (h_mixed_step_mem :
      ∀ i : Fin n, ∀ j : Fin n,
        x + h • EuclideanSpace.basisFun (Fin n) ℝ i +
          h • EuclideanSpace.basisFun (Fin n) ℝ j ∈ D) :
    matrixFrobeniusNorm (forwardHessian f x h - ConvexAnalysis.hessian f x) ≤
      ((5 : ℝ) / 3) * (γ : ℝ) * h * n := by
  let E : Matrix (Fin n) (Fin n) ℝ := forwardHessian f x h - ConvexAnalysis.hessian f x
  have hsqrtnsq : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
    -- Rewrite `sqrt (n^2)` to `n` on the nonnegative real line.
    have hcast : (((n * n : ℕ) : ℝ)) = (n : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast (show n * n = n ^ (2 : ℕ) by rw [pow_two])
    rw [hcast]
    simp
  calc
    matrixFrobeniusNorm E ≤ Real.sqrt ((n * n : ℕ) : ℝ) * matrixMaxEntryNorm E :=
      matrixFrobeniusNorm_le_sqrt_mul_matrixMaxEntryNorm E
    _ ≤ Real.sqrt ((n * n : ℕ) : ℝ) * (((5 : ℝ) / 3) * (γ : ℝ) * h) := by
      gcongr
      exact maxEntryNorm_forwardHessian_sub_hessian_le
        (D := D) (f := f) (x := x) (h := h) (γ := γ)
        hD_open hD_convex hx hf h_hessian_lipschitz hh h_forward_step_mem
        h_mixed_step_mem
    _ = ((5 : ℝ) / 3) * (γ : ℝ) * h * n := by
      rw [hsqrtnsq]
      ring

end ReasLib
