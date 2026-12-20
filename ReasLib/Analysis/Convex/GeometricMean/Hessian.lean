/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.GeometricMean
public import ReasLib.Analysis.Calculus.Hessian.Coordinate
import ReasLib.Analysis.Convex.Hessian

/-!
# Hessian of the negative geometric mean

On the positive orthant in nonzero dimension, the Hessian quadratic form of
the negative geometric mean is the second derivative along a line. Its formula
involves the sum and the sum of squares of the coordinate ratios `z i / x i`.
Cauchy–Schwarz yields positive semidefiniteness of the Hessian and hence
convexity on the positive orthant.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 4.
-/

open scoped BigOperators Matrix

namespace Real

/-- The Hessian quadratic form for the negative geometric mean. -/
public lemma negGeometricMean_hessian_quadratic_form {n : Nat} (hn : n ≠ 0) {x z : Fin n → Real}
    (hx : ∀ i, 0 < x i) :
    star z ⬝ᵥ
        (hessianMatrix (fun x : Fin n → Real =>
          -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) x *ᵥ z) =
      (1 / (n : Real)) ^ 2 *
        (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) *
        ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
  classical
  let g : (Fin n → Real) → Real :=
    fun x => -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))
  have hline :
      deriv (deriv (fun t : ℝ => g (x + t • z))) 0 =
        (1 / (n : Real)) ^ 2 * g x *
          ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
    simpa [g] using (Real.deriv_deriv_negGeometricMean_line_zero (n := n) hn (x := x) (z := z) hx)
  have hquad :
      deriv (deriv (fun t : ℝ => g (x + t • z))) 0 =
        star z ⬝ᵥ (hessianMatrix g x *ᵥ z) := by
    have hopen : IsOpen {x : Fin n → Real | ∀ i, 0 < x i} := isOpen_posOrthant
    have hcont :
        ContDiffOn ℝ 2 g {x : Fin n → Real | ∀ i, 0 < x i} := by
      simpa [g] using (contDiffOn_negGeomMean_pos (n := n))
    have hxC : x + (0 : ℝ) • z ∈ {x : Fin n → Real | ∀ i, 0 < x i} := by
      simpa using hx
    simpa [g] using
      (line_second_deriv_eq_quadratic_form (hopen := hopen) (hcont := hcont)
        (y := x) (z := z) (t := 0) hxC)
  calc
    star z ⬝ᵥ
        (hessianMatrix (fun x : Fin n → Real =>
          -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) x *ᵥ z)
        = deriv (deriv (fun t : ℝ => g (x + t • z))) 0 := by
            simpa [g] using hquad.symm
    _ = (1 / (n : Real)) ^ 2 * g x *
          ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := hline
    _ = (1 / (n : Real)) ^ 2 *
          (-(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) *
          ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
          simp [g]

/-- The Hessian of the negative geometric mean is positive semidefinite on the positive orthant. -/
public lemma negGeometricMean_hessian_posSemidef {n : Nat} (hn : n ≠ 0) :
    ∀ x, (∀ i, 0 < x i) →
      Matrix.PosSemidef
        (hessianMatrix (fun x : Fin n → Real =>
          -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) x) := by
  intro x hx
  classical
  let g : (Fin n → Real) → Real :=
    fun x => -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))
  refine (Matrix.posSemidef_iff_dotProduct_mulVec (M := hessianMatrix g x)).2 ?_
  refine ⟨?hsymm, ?hquad⟩
  · have hopen : IsOpen {x : Fin n → Real | ∀ i, 0 < x i} := isOpen_posOrthant
    have hcont :
        ContDiffOn ℝ 2 g {x : Fin n → Real | ∀ i, 0 < x i} := by
      simpa [g] using (contDiffOn_negGeomMean_pos (n := n))
    simpa [g] using (hessian_symm (hopen := hopen) (hcont := hcont) (x := x) hx)
  · intro z
    have hquad_form :
        star z ⬝ᵥ (hessianMatrix g x *ᵥ z) =
          (1 / (n : Real)) ^ 2 * g x *
            ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
      have hquad' :=
        Real.negGeometricMean_hessian_quadratic_form (n := n) hn (x := x) (z := z) hx
      simpa [g] using hquad'
    have hnonneg :
        0 ≤ (1 / (n : Real)) ^ 2 * g x *
          ((∑ i, z i / x i) ^ 2 - (n : Real) * ∑ i, (z i / x i) ^ 2) := by
      simpa [g] using (Real.negGeometricMean_line_curvature_nonneg (x := x) (z := z) hx)
    rw [hquad_form]
    exact hnonneg

/-- Convexity of the negative geometric mean on the positive orthant. -/
public lemma convexOn_negGeometricMean_pos {n : Nat} (hn : n ≠ 0) :
    ConvexOn ℝ {x | ∀ i, 0 < x i}
      (fun x : Fin n → Real =>
        -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real)))) := by
  have hC : Convex ℝ {x : Fin n → Real | ∀ i, 0 < x i} := convex_posOrthant
  have hopen : IsOpen {x : Fin n → Real | ∀ i, 0 < x i} := isOpen_posOrthant
  have hcont :
      ContDiffOn ℝ 2 (fun x : Fin n → Real =>
        -(Real.rpow (Finset.univ.prod (fun i => x i)) (1 / (n : Real))))
        {x : Fin n → Real | ∀ i, 0 < x i} := contDiffOn_negGeomMean_pos
  refine convexOn_of_hessian_posSemidef (hC := hC) (hopen := hopen)
    (hcont := hcont) ?_
  intro x hx
  exact Real.negGeometricMean_hessian_posSemidef (n := n) hn x hx

end Real
