/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.CoordinateEnergy
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Causal supply and forcing bounds for ADMM

The supply pairs the zero-extended coordinates of the discounted input minus
the output with the lag-filtered output. Splitting the input into a zero-state
feedback term and a disturbance splits the supply into the feedback supply
and a forcing pairing.

If the total supply is nonnegative and the feedback supply is bounded above
by minus a positive margin times the output energy, the output energy norm
is bounded by the disturbance energy norm times the lag-operator bound divided
by that margin.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace ADMM.UnitCircle.Causal

/-- The two-block convex supply for already discounted ℓ² input `v` and output `y`
sums the real inner products of the zero-extended coordinates of `v - y` with the
lag-filtered coordinates of `y`. -/
noncomputable def pairedSupply {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (v y : ℕ → BlockVector m) (hv : Memℓp v 2) (hy : Memℓp y 2) : ℝ :=
  ∑ b : Fin 2, ∑ a : Fin m,
    (inner ℂ (coordinateLp v hv b a - coordinateLp y hy b a)
      (Fourier.lagOperator c α b (coordinateLp y hy b a))).re

/-- For a fixed output `y`, equal input sequences give the same paired supply
with any square-summability proofs for the inputs. -/
theorem pairedSupply_congr_input {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (v w y : ℕ → BlockVector m) (hv : Memℓp v 2) (hw : Memℓp w 2) (hy : Memℓp y 2)
    (h : v = w) : pairedSupply c α v y hv hy = pairedSupply c α w y hw hy := by
  subst w
  rfl

/-- The forcing contribution sums the real inner products of the zero-extended
coordinates of the discounted disturbance `e` with the lag-filtered coordinates
of the discounted output `y`, using the same lag operators as the Parseval and
convexity inequalities. -/
noncomputable def forcingPairing {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (e y : ℕ → BlockVector m) (he : Memℓp e 2) (hy : Memℓp y 2) : ℝ :=
  ∑ b : Fin 2, ∑ a : Fin m,
    (inner ℂ (coordinateLp e he b a)
      (Fourier.lagOperator c α b (coordinateLp y hy b a))).re

/-- The forcing pairing is bounded above by the uniform lag-operator bound
times the product of the square roots of the forcing and output coordinate energies. -/
theorem forcingPairing_le {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (e y : ℕ → BlockVector m) (he : Memℓp e 2) (hy : Memℓp y 2) :
    forcingPairing c α e y he hy ≤ Fourier.lagUniformBound c α *
      √(coordinateEnergy e he) * √(coordinateEnergy y hy) :=
  Fourier.disturbance_cross_bound_curried c α (coordinateLp e he) (coordinateLp y hy)

/-- Splitting the exact feedback input into the zero-state input and forcing
splits its supply into precisely the two terms used in the small-gain bound. -/
theorem pairedSupply_split {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (u e y : ℕ → BlockVector m) (hu : Memℓp u 2) (he : Memℓp e 2) (hy : Memℓp y 2) :
    pairedSupply c α (e + u) y (he.add hu) hy =
      pairedSupply c α u y hu hy + forcingPairing c α e y he hy := by
  unfold pairedSupply forcingPairing
  simp_rw [coordinateLp_add e u he hu]
  simp only [add_sub_assoc, inner_add_left, Complex.add_re, Finset.sum_add_distrib]
  ring

/-- Nonnegative total supply and strict output separation with margin `δ > 0`
bound the square root of the output energy by the square root of the forcing
energy times the uniform lag bound divided by `δ`. This includes zero output
in any dimension. -/
theorem output_energy_bound_of_supply {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (u e y : ℕ → BlockVector m) (hu : Memℓp u 2) (he : Memℓp e 2) (hy : Memℓp y 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hnonneg : 0 ≤ pairedSupply c α (e + u) y (he.add hu) hy)
    (hsep : pairedSupply c α u y hu hy ≤ -δ * coordinateEnergy y hy) :
    √(coordinateEnergy y hy) ≤
      Fourier.lagUniformBound c α / δ * √(coordinateEnergy e he) := by
  rw [pairedSupply_split c α u e y hu he hy] at hnonneg
  have hcross := forcingPairing_le c α e y he hy
  have hey : 0 ≤ coordinateEnergy y hy :=
    (sq_nonneg _).trans (coordinateEnergy_bounds y hy).1
  have hs := Real.sq_sqrt hey
  have hse := Real.sqrt_nonneg (coordinateEnergy e he)
  have hB := Fourier.lagUniformBound_pos c α
  by_cases hy0 : √(coordinateEnergy y hy) = 0
  · rw [hy0]
    exact mul_nonneg (div_nonneg hB.le hδ.le) hse
  · have hyp : 0 < √(coordinateEnergy y hy) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hy0)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' hδ).mpr
    have henergy : δ * coordinateEnergy y hy ≤
        Fourier.lagUniformBound c α * √(coordinateEnergy e he) * √(coordinateEnergy y hy) := by
      linarith only [hnonneg, hsep, hcross]
    apply (mul_le_mul_iff_left₀ hyp).mp
    calc
      (δ * √(coordinateEnergy y hy)) * √(coordinateEnergy y hy) =
          δ * coordinateEnergy y hy := by
        rw [mul_assoc, ← pow_two, hs]
      _ ≤ _ := henergy

end ADMM.UnitCircle.Causal
