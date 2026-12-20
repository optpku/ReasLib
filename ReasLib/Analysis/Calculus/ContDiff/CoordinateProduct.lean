/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import ReasLib.Algebra.BigOperators.Erase
import ReasLib.Algebra.BigOperators.OffDiag

/-!
# Derivatives of the coordinate product

The product of finitely many real coordinates is twice continuously differentiable
on any set. Along the line `x + t • z` through a point with no zero coordinates,
the first derivative at `t = 0` is the product at `x` times the sum of the
ratios `z i / x i`. The second derivative is the same product times the
sum of products of ratios over ordered pairs of distinct coordinates.

The line product stays nonzero near zero when the base coordinates are positive.
-/

public section

open scoped BigOperators

/-- The coordinate product is `C^2` on any set. -/
lemma contDiffOn_prod_coord {n : Nat} {C : Set (Fin n → Real)} :
    ContDiffOn ℝ 2 (fun x : Fin n → Real => ∏ i, x i) C := by
  exact contDiffOn_prod (fun i _ => (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contDiffOn)

open scoped Topology

namespace Real

/-- First derivative of the coordinate product along a line at `0`. -/
lemma deriv_coordProd_line_zero {n : Nat} {x z : Fin n → Real} (hx : ∀ i, x i ≠ 0) :
    let P : ℝ → ℝ := fun t => Finset.univ.prod (fun i => x i + t * z i)
    deriv P 0 = (Finset.univ.prod (fun i => x i)) * Finset.univ.sum (fun i => z i / x i) := by
  classical
  dsimp
  have hderiv_linear : ∀ i, deriv (fun t => x i + t * z i) 0 = z i := by
    intro i
    calc
      deriv (fun t => x i + t * z i) 0 =
          deriv (fun t => t * z i) 0 := by
            simp
      _ = z i := by
            simp
  have hdiff :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun t => x i + t * z i) 0 := by
    intro i hi
    simp
  have hderiv :
      deriv (fun t => Finset.univ.prod (fun i => x i + t * z i)) 0 =
        ∑ i, (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j)) * z i := by
    simpa [smul_eq_mul, hderiv_linear] using
      (deriv_fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun i t => x i + t * z i) (x := 0) hdiff)
  have hprod_erase :
      ∀ i, (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j)) =
        (Finset.univ.prod (fun j => x j)) / x i := by
    intro i
    have hx_i : x i ≠ 0 := hx i
    have hmul :
        x i * (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j)) =
          Finset.univ.prod (fun j => x j) := by
      simpa using
        (Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin n)))
          (f := fun j => x j) (a := i) (h := Finset.mem_univ i))
    field_simp [hx_i]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  calc
    deriv (fun t => Finset.univ.prod (fun i => x i + t * z i)) 0 =
        ∑ i, (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j)) * z i := hderiv
    _ = ∑ i, ((Finset.univ.prod (fun j => x j)) / x i) * z i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hprod_erase i]
    _ = ∑ i, (Finset.univ.prod (fun j => x j)) * (z i / x i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hstep :
              (Finset.univ.prod (fun j => x j) / x i) * z i =
                (Finset.univ.prod (fun j => x j) * z i) / x i := by
            simpa using
              (div_mul_eq_mul_div₀ (Finset.univ.prod (fun j => x j)) (z i) (x i))
          calc
            (Finset.univ.prod (fun j => x j) / x i) * z i =
                (Finset.univ.prod (fun j => x j) * z i) / x i := hstep
            _ = (Finset.univ.prod (fun j => x j)) * (z i / x i) := by
                  simp [mul_div_assoc]
    _ = (Finset.univ.prod (fun j => x j)) * Finset.univ.sum (fun i => z i / x i) := by
          simp [Finset.mul_sum]

/-- Second derivative of the coordinate product along a line at `0`. -/
lemma deriv_deriv_coordProd_line_zero {n : Nat} {x z : Fin n → Real} (hx : ∀ i, x i ≠ 0) :
    let P : ℝ → ℝ := fun t => Finset.univ.prod (fun i => x i + t * z i)
    deriv (deriv P) 0 =
      (Finset.univ.prod (fun i => x i)) *
        ((Finset.univ.sum (fun i => z i / x i)) ^ 2 -
          Finset.univ.sum (fun i => (z i / x i) ^ 2)) := by
  classical
  dsimp
  set u : Fin n → Real := fun i => z i / x i
  have hderiv_t :
      (fun t => deriv (fun s => Finset.univ.prod (fun i => x i + s * z i)) t) =
        fun t =>
          ∑ i, (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) * z i := by
    funext t
    have hdiff :
        ∀ i ∈ (Finset.univ : Finset (Fin n)),
          DifferentiableAt ℝ (fun s => x i + s * z i) t := by
      intro i hi
      simp
    simpa [smul_eq_mul] using
      (deriv_fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun i s => x i + s * z i) (x := t) hdiff)
  have hderiv_prod :
      ∀ i,
        deriv (fun t => Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) 0 =
          Finset.sum (s := (Finset.univ.erase i)) (fun j =>
            (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j) := by
    intro i
    have hdiff :
        ∀ j ∈ (Finset.univ.erase i),
          DifferentiableAt ℝ (fun t => x j + t * z j) 0 := by
      intro j hj
      simp
    simpa [smul_eq_mul] using
      (deriv_fun_finsetProd (u := (Finset.univ.erase i))
        (f := fun j t => x j + t * z j) (x := 0) hdiff)
  have hdiff_sum :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ
          (fun t =>
            (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) * z i) 0 := by
    intro i hi
    have hdiff_prod :
        DifferentiableAt ℝ
          (fun t => Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) 0 := by
      simpa  using
        (DifferentiableAt.fun_finsetProd (u := (Finset.univ.erase i))
          (f := fun j t => x j + t * z j) (x := 0) (by
            intro j hj
            simp
          ))
    simpa using hdiff_prod.mul_const (z i)
  have hderiv2 :
      deriv (deriv (fun t => Finset.univ.prod (fun i => x i + t * z i))) 0 =
        ∑ i, deriv (fun t =>
          (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) * z i) 0 := by
    simpa [hderiv_t] using
      (deriv_fun_sum (u := (Finset.univ : Finset (Fin n)))
        (A := fun i t =>
          (Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) * z i)
        (x := 0) hdiff_sum)
  have hderiv2' :
      deriv (deriv (fun t => Finset.univ.prod (fun i => x i + t * z i))) 0 =
        ∑ i,
          (deriv
              (fun t =>
                Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) 0) *
            z i := by
    refine hderiv2.trans ?_
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp
  have hderiv2'' :
      deriv (deriv (fun t => Finset.univ.prod (fun i => x i + t * z i))) 0 =
        ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
          (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j * z i)) := by
    calc
      deriv (deriv (fun t => Finset.univ.prod (fun i => x i + t * z i))) 0 =
          ∑ i,
            (deriv
                (fun t =>
                  Finset.prod (s := (Finset.univ.erase i)) (fun j => x j + t * z j)) 0) *
              z i := hderiv2'
      _ =
          ∑ i,
            (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
                (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j)) *
              z i := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [hderiv_prod i]
      _ =
          ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
            (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j * z i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                (Finset.sum_mul (s := (Finset.univ.erase i))
                  (f := fun j =>
                    (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j)
                  (a := z i))
  have hrewrite :
      ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
        (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j * z i)) =
        ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
          (Finset.univ.prod (fun k => x k)) * (z i / x i) * (z j / x j))) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hprod :
        (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) =
          (Finset.univ.prod (fun k => x k)) / x i / x j :=
      prod_erase_erase_eq_div (x := x) (hx := hx) (i := i) (j := j) hj
    calc
      (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j * z i =
          ((Finset.univ.prod (fun k => x k)) / x i / x j) * z j * z i := by
            simp [hprod]
      _ = (Finset.univ.prod (fun k => x k)) * (z i / x i) * (z j / x j) := by
            simp [div_eq_mul_inv]
            ring_nf
  have hfactor :
      ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
        (Finset.univ.prod (fun k => x k)) * (z i / x i) * (z j / x j))) =
        (Finset.univ.prod (fun k => x k)) *
          ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) := by
    have hrewrite' :
        ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
          (Finset.univ.prod (fun k => x k)) * (z i / x i) * (z j / x j))) =
          ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
            (Finset.univ.prod (fun k => x k)) * u i * u j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [u, mul_comm, mul_left_comm]
    have hfactor' :
        (Finset.univ.prod (fun k => x k)) *
            ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) =
          ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
            (Finset.univ.prod (fun k => x k)) * u i * u j)) := by
      have houter :
          (Finset.univ.prod (fun k => x k)) *
              ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) =
            ∑ i, (Finset.univ.prod (fun k => x k)) *
              (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) := by
        simpa using
          (Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
            (f := fun i => Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j))
            (a := Finset.univ.prod (fun k => x k)))
      have hinner :
          ∀ i,
            (Finset.univ.prod (fun k => x k)) *
                (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) =
              Finset.sum (s := (Finset.univ.erase i)) (fun j =>
                (Finset.univ.prod (fun k => x k)) * u i * u j) := by
        intro i
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (Finset.mul_sum (s := (Finset.univ.erase i)) (f := fun j => u i * u j)
            (a := Finset.univ.prod (fun k => x k)))
      calc
        (Finset.univ.prod (fun k => x k)) *
            ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) =
            ∑ i, (Finset.univ.prod (fun k => x k)) *
              (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) := houter
        _ =
            ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
              (Finset.univ.prod (fun k => x k)) * u i * u j)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hinner i
    calc
      ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
          (Finset.univ.prod (fun k => x k)) * (z i / x i) * (z j / x j))) =
          ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
            (Finset.univ.prod (fun k => x k)) * u i * u j)) := hrewrite'
      _ = (Finset.univ.prod (fun k => x k)) *
            ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) := by
          simpa using hfactor'.symm
  have hsum :
      ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) =
        (Finset.univ.sum u) ^ 2 - Finset.univ.sum (fun i => (u i) ^ 2) :=
    sum_erase_mul_sum_eq_sum_sq_sub_sum_sq (u := u)
  calc
    deriv (deriv (fun t => Finset.univ.prod (fun i => x i + t * z i))) 0 =
        ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
          (Finset.prod (s := ((Finset.univ.erase i).erase j)) (fun k => x k)) * z j * z i)) :=
          hderiv2''
    _ =
        ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j =>
          (Finset.univ.prod (fun k => x k)) * (z i / x i) * (z j / x j))) := hrewrite
    _ =
        (Finset.univ.prod (fun k => x k)) *
          ∑ i, (Finset.sum (s := (Finset.univ.erase i)) (fun j => u i * u j)) := hfactor
    _ =
        (Finset.univ.prod (fun i => x i)) *
          ((Finset.univ.sum u) ^ 2 - Finset.univ.sum (fun i => (u i) ^ 2)) := by
          rw [hsum]
    _ = (Finset.univ.prod (fun i => x i)) *
          ((Finset.univ.sum (fun i => z i / x i)) ^ 2 -
            Finset.univ.sum (fun i => (z i / x i) ^ 2)) := by
          simp [u]

/-- The line product is nonzero near `0` when the base point is positive. -/
lemma eventually_coordProd_line_ne_zero {n : Nat} {x z : Fin n → Real} (hx : ∀ i, 0 < x i) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (Finset.univ.prod (fun i => x i + t * z i)) ≠ 0 := by
  have hcont : Continuous (fun t : ℝ => ∏ i, (x i + t * z i)) :=
    continuous_finsetProd _ fun i _ => continuous_const.add (continuous_id.mul_const (z i))
  apply hcont.continuousAt.eventually_ne
  simpa using (Finset.prod_pos (fun i _ => hx i)).ne'

/-- The derivative of the line product is differentiable at `0`. -/
lemma differentiableAt_deriv_coordProd_line_zero {n : Nat} {x z : Fin n → Real} :
    DifferentiableAt ℝ
      (fun t => deriv (fun s => Finset.univ.prod (fun i => x i + s * z i)) t) 0 := by
  have hsmooth : ContDiff ℝ 2 (fun t : ℝ => ∏ i, (x i + t * z i)) :=
    contDiff_prod fun i _ => contDiff_const.add (contDiff_id.mul contDiff_const)
  exact hsmooth.differentiable_deriv_two.differentiableAt

end Real
