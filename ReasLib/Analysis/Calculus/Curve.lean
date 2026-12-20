/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Derivatives of curves and positive tangent directions

The chain rule for a curve in a finite real coordinate space expresses the
velocity of its image by applying the Fréchet derivative to the original
velocity. In coordinates this is a sum of the coordinate velocities times
the images of the basis vectors. In a real normed space, the initial
velocity of a differentiable curve that stays in a set for sufficiently
small positive times belongs to the positive tangent cone at its starting
point.
-/

@[expose] public section

private theorem coordinate_basis_eq_single {n : ℕ} (j : Fin n) :
    (fun i : Fin n => if j = i then (1 : ℝ) else 0) = Pi.single j 1 := by
  ext i
  simp [Pi.single_apply, eq_comm]

/- ReasLib/Analysis/Calculus/Curve.lean: -/
/-- Composing a differentiable map between finite real coordinate spaces with a curve
whose coordinates are differentiable yields a differentiable curve. Its derivative is the
Fréchet derivative applied to the velocity, equivalently the sum of the coordinate velocities
times the images of the coordinate basis vectors. -/
theorem differentiable_comp_coordinate_curve
    {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)) :
    let γ : ℝ → (Fin n → ℝ) := fun t j => x j t
    Differentiable ℝ (fun t => f (γ t)) ∧
      ∀ t : ℝ,
        deriv (fun s => f (γ s)) t = (fderiv ℝ f (γ t)) (deriv γ t) ∧
          (fderiv ℝ f (γ t)) (deriv γ t) =
            ∑ j : Fin n, (deriv (x j) t) •
              (fderiv ℝ f (γ t)) (Pi.single j (1 : ℝ)) := by
  dsimp only
  have hγ : Differentiable ℝ (fun t : ℝ => fun j : Fin n => x j t) :=
    differentiable_pi'' hx
  refine ⟨hf.comp hγ, ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · exact fderiv_comp_deriv t (hf _) (hγ t)
  · rw [deriv_pi (fun j => hx j t)]
    simpa only [coordinate_basis_eq_single] using!
      (LinearMap.pi_apply_eq_sum_univ
        (fderiv ℝ f (fun j => x j t)).toLinearMap (fun j => deriv (x j) t))

open Set Filter Topology
/-- The velocity of a right-feasible differentiable curve is a positive tangent direction. -/
theorem HasDerivAt.mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} {x v : E} {γ : ℝ → E}
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = x)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ F) : v ∈ posTangentConeAt F x := by
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n, 0 < t n := by intro n; dsimp [t]; positivity
  have htw : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hpos⟩
  have hd : Tendsto (fun n => γ (t n)-x) atTop (𝓝 0) := by
    simpa only [h0,sub_self] using! (hγ.continuousAt.tendsto.comp ht).sub_const x
  have hm : ∀ᶠ n in atTop, x + (γ (t n)-x) ∈ F := by
    simpa only [add_sub_cancel] using! htw.eventually hF
  have hs := hγ.tendsto_slope_zero_right.comp htw
  have hprod : Tendsto (fun n : ℕ => ((n:ℝ)+1).toNNReal • (γ (t n)-x))
      atTop (𝓝 v) := by
    apply hs.congr'
    apply Eventually.of_forall
    intro n
    simp only [Function.comp_def,h0,t,one_div,
      inv_inv,NNReal.smul_def,Real.coe_toNNReal ((n:ℝ)+1) (by positivity),zero_add]
  exact mem_tangentConeAt_of_seq atTop (fun n : ℕ => ((n:ℝ)+1).toNNReal)
    (fun n => γ (t n)-x) hd hm hprod
