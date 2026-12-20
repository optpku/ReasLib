/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.BoltzmannEntropy
public import ReasLib.Analysis.Convex.HilbertSum.Finite
public import ReasLib.Analysis.Normed.Lp.CoordinateEquiv
import ReasLib.Data.EReal.FiniteSum

/-!
# Discrete Boltzmann entropy

The discrete Boltzmann entropy on real `N`-tuples is the sum of the scalar
Boltzmann entropies in each coordinate. On the nonnegative orthant it is the
sum of `xᵢ log xᵢ - xᵢ`, with zero contributing zero. A negative coordinate
gives positive infinity. Pullback from the finite Hilbert direct sum gives
membership in `Γ₀`, the class of proper lower semicontinuous convex functions.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces* (2nd ed., 2017), Chapter 9.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The discrete entropy on real `N`-tuples is the pullback of the direct sum of the scalar
Boltzmann entropies along the canonical coordinate map into `lp` at exponent two. -/
noncomputable def discreteEntropy (N : ℕ) : (Fin N → ℝ) → Set.Ioi (⊥ : EReal) :=
  fun x ↦
    directSumFunction (fun _ : Fin N ↦ boltzmannEntropy) (Equiv.lpPiLp.symm (WithLp.toLp 2 x))

/-- The extended-real value of discrete entropy is the sum of the coordinate Boltzmann
entropies. -/
@[simp] theorem discreteEntropy_apply (N : ℕ) (x : Fin N → ℝ) :
    (discreteEntropy N x : EReal) = ∑ i, (boltzmannEntropy (x i) : EReal) := by
  let y : Fin N → ℝ :=
    ((Equiv.lpPiLp.symm (WithLp.toLp 2 x) : lp (fun _ : Fin N ↦ ℝ) 2) : Fin N → ℝ)
  have hy : y = x := by
    ext i
    rfl
  calc
    (discreteEntropy N x : EReal) = ∑ i, (boltzmannEntropy (y i) : EReal) := by
      simp only [discreteEntropy, directSumFunction_apply, y]
    _ = ∑ i, (boltzmannEntropy (x i) : EReal) := by rw [hy]

/-- Discrete entropy is the real sum of `xᵢ log xᵢ - xᵢ` if every coordinate is nonnegative
and is `+∞` if any coordinate is negative. -/
theorem discreteEntropy_eq_if_nonneg (N : ℕ) (x : Fin N → ℝ) :
    (discreteEntropy N x : EReal) =
      if ∀ i, 0 ≤ x i then ((∑ i, (x i * Real.log (x i) - x i) : ℝ) : EReal) else ⊤ := by
  by_cases hnonneg : ∀ i, 0 ≤ x i
  · rw [ite_eq_left hnonneg, discreteEntropy_apply]
    calc
      ∑ i, (boltzmannEntropy (x i) : EReal)
          = ∑ i, ((x i * Real.log (x i) - x i : ℝ) : EReal) :=
            Finset.sum_congr rfl (fun i _ ↦ boltzmannEntropy_apply_of_nonneg (hnonneg i))
      _ = ((∑ i, (x i * Real.log (x i) - x i) : ℝ) : EReal) :=
        ereal_sum_coe Finset.univ (fun i : Fin N ↦ x i * Real.log (x i) - x i)
  · rw [ite_eq_right hnonneg, discreteEntropy_apply]
    obtain ⟨i, hi⟩ := not_forall.mp hnonneg
    exact EReal.finset_sum_eq_top_of_mem_eq_top Finset.univ
      (fun j : Fin N ↦ boltzmannEntropy (x j)) (Finset.mem_univ i)
      (boltzmannEntropy_apply_of_neg (lt_of_not_ge hi))

/-- Pulling back the finite direct sum of Boltzmann entropies along the real coordinate
equivalence gives a member of `Γ₀` on real `N`-tuples. -/
theorem discreteEntropy_pullback_mem_gammaZero (N : ℕ) :
    (fun x : Fin N → ℝ ↦
      directSumFunction (fun _ : Fin N ↦ boltzmannEntropy) (lp.finRealContinuousLinearEquiv N x)) ∈
      Γ₀(Fin N → ℝ) :=
  mem_gammaZero_comp_continuousLinearEquiv
    (directSumFunction_mem_gammaZero_of_forall_mem_gammaZero
      (f := fun _ : Fin N ↦ boltzmannEntropy)
      (hf := fun _ ↦ boltzmannEntropy_mem_gammaZero))
    (lp.finRealContinuousLinearEquiv N)

/-- The discrete entropy on the real coordinate space `Fin N → ℝ` belongs to `Γ₀`. -/
theorem discreteEntropy_mem_gammaZero (N : ℕ) :
    discreteEntropy N ∈ Γ₀(Fin N → ℝ) := by
  have hpullback : discreteEntropy N =
      fun x : Fin N → ℝ ↦
        directSumFunction (fun _ : Fin N ↦ boltzmannEntropy)
          (lp.finRealContinuousLinearEquiv N x) := by
    funext x
    simp only [discreteEntropy, lp.finRealContinuousLinearEquiv_apply]
  rw [hpullback]
  exact discreteEntropy_pullback_mem_gammaZero N

end ERealFunction
