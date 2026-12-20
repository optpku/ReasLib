/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import ReasLib.Probability.TransitionMatrix
public import ReasLib.Probability.Kernel.Matrix

/-!
# The random-scan Gibbs sampler

A transition chooses a site according to a prescribed probability mass
function and resamples that site's spin from the target law conditioned
on the configuration outside the site. For finite spin spaces and positive
mass on every single-site conditioning fiber, the resulting matrix has
probability mass functions as rows and defines a Markov kernel.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Λ : Type u} {S : Type v}

private theorem sameOutside_iff_eq_update (x y : Λ → S) (i : Λ) :
    (∀ j : Λ, j ≠ i → y j = x j) ↔ y = Function.update x i (y i) := by
  simp [Function.eq_update_iff]

/-- The mass that `π` assigns to the cylinder obtained by fixing all coordinates of `x` except the
`i`-th one. -/
@[expose] def gibbsCoordinateMarginal (π : PMF (Λ → S)) (x : Λ → S) (i : Λ) : ℝ≥0∞ :=
  ∑' σ : S, π (Function.update x i σ)

/-- The single-site conditioning fibers of `π` are nonvanishing if every cylinder obtained by
fixing all coordinates except one has positive `π`-mass, so every single-site Gibbs ratio has a
nonzero denominator. -/
@[expose] def HasPositiveGibbsCoordinateMarginals (π : PMF (Λ → S)) : Prop :=
  ∀ x : Λ → S, ∀ i : Λ, gibbsCoordinateMarginal π x i ≠ 0

/-- The single-site Gibbs transition weight from `x` to `y` obtained by updating the coordinate
`i`. It is the Gibbs ratio when `y = x^{i,y(i)}` and vanishes otherwise. -/
@[expose] def gibbsCoordinateTransitionWeight (π : PMF (Λ → S)) (x : Λ → S) (i : Λ) (y : Λ → S) :
    ℝ≥0∞ :=
  if y = Function.update x i (y i) then
    π y / gibbsCoordinateMarginal π x i
  else
    0

/-- The random-site Gibbs transition matrix chooses a site `i` with law `q` and weights each
replacement by its `π`-mass divided by the mass of the single-site conditioning fiber. -/
@[expose] def gibbsSamplerMatrix (q : PMF Λ) (π : PMF (Λ → S)) :
    (Λ → S) → (Λ → S) → ℝ≥0∞ :=
  fun x y ↦ ∑' i : Λ, q i * gibbsCoordinateTransitionWeight π x i y

/-- Evaluating the Gibbs sampler matrix gives the site-averaged single-site Gibbs weights. -/
theorem gibbsSamplerMatrix_apply
    (q : PMF Λ) (π : PMF (Λ → S)) (x y : Λ → S) :
    gibbsSamplerMatrix q π x y =
      ∑' i : Λ, q i * gibbsCoordinateTransitionWeight π x i y :=
  rfl

/-- The discrete kernel associated with the Gibbs sampler matrix on configurations, with the
top measurable space on both the input and output. -/
abbrev gibbsSamplerKernel (q : PMF Λ) (π : PMF (Λ → S)) :
    Kernel[⊤, ⊤] (Λ → S) (Λ → S) :=
  @discreteMatrixKernel _ _ ⊤ ⊤ _ (gibbsSamplerMatrix q π)

variable [Fintype S]

private theorem gibbsCoordinateMarginal_ne_top (π : PMF (Λ → S)) (x : Λ → S) (i : Λ) :
    gibbsCoordinateMarginal π x i ≠ ∞ := by
  rw [gibbsCoordinateMarginal, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun σ _ ↦ π.apply_ne_top _

/-- On a finite spin space, if every configuration has nonzero mass under `π`,
then every single-site conditioning fiber has positive mass. -/
theorem hasPositiveGibbsCoordinateMarginals_of_apply_ne_zero
    (π : PMF (Λ → S)) (hπ : ∀ x : Λ → S, π x ≠ 0) :
    HasPositiveGibbsCoordinateMarginals π := by
  intro x i
  have hle : π x ≤ gibbsCoordinateMarginal π x i := by
    rw [gibbsCoordinateMarginal, tsum_fintype]
    simpa using
      (Finset.single_le_sum
        (fun σ _ ↦ show 0 ≤ π (Function.update x i σ) from bot_le)
        (Finset.mem_univ (x i)) :
          π (Function.update x i (x i)) ≤ ∑ σ : S, π (Function.update x i σ))
  intro hzero
  exact hπ x (le_antisymm (hzero ▸ hle) bot_le)

private def gibbsCoordinateConditional (π : PMF (Λ → S)) (x : Λ → S) (i : Λ)
    (h : gibbsCoordinateMarginal π x i ≠ 0) : PMF S :=
  PMF.normalize (fun σ ↦ π (Function.update x i σ)) h
    (gibbsCoordinateMarginal_ne_top π x i)

private theorem gibbsCoordinateConditional_apply
    (π : PMF (Λ → S)) (x : Λ → S) (i : Λ) (σ : S)
    (h : gibbsCoordinateMarginal π x i ≠ 0) :
    gibbsCoordinateConditional π x i h σ =
      π (Function.update x i σ) / gibbsCoordinateMarginal π x i := by
  simpa only [gibbsCoordinateConditional, gibbsCoordinateMarginal, div_eq_mul_inv] using
    (PMF.normalize_apply (f := fun τ : S ↦ π (Function.update x i τ))
      h (gibbsCoordinateMarginal_ne_top π x i) σ)

private def gibbsCoordinateUpdatePMF (π : PMF (Λ → S)) (x : Λ → S) (i : Λ)
    (h : gibbsCoordinateMarginal π x i ≠ 0) : PMF (Λ → S) :=
  (gibbsCoordinateConditional π x i h).map (Function.update x i)

private theorem gibbsCoordinateUpdatePMF_apply
    (π : PMF (Λ → S)) (x y : Λ → S) (i : Λ)
    (h : gibbsCoordinateMarginal π x i ≠ 0) :
    gibbsCoordinateUpdatePMF π x i h y = gibbsCoordinateTransitionWeight π x i y := by
  classical
  have hmap :
      gibbsCoordinateUpdatePMF π x i h y =
        ∑ σ : S,
          if y = Function.update x i σ then
            gibbsCoordinateConditional π x i h σ
          else
            0 := by
    rw [gibbsCoordinateUpdatePMF, PMF.map_apply, tsum_fintype]
  rw [hmap, gibbsCoordinateTransitionWeight]
  by_cases hy : y = Function.update x i (y i)
  · rw [ite_eq_left hy]
    rw [Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _)]
    · rw [ite_eq_left hy]
      rw [gibbsCoordinateConditional_apply π x i (y i) h]
      have hπy : π y = π (Function.update x i (y i)) := congrArg π hy
      rw [← hπy]
    · intro σ _ hσ
      have hyσ : y ≠ Function.update x i σ := by
        intro hEq
        have hEq' : Function.update x i (y i) = Function.update x i σ :=
          hy.symm.trans hEq
        exact hσ ((Function.update_injective x i hEq').symm)
      simp [hyσ]
  · rw [ite_eq_right hy]
    apply Finset.sum_eq_zero
    intro σ _
    have hyσ : y ≠ Function.update x i σ := fun hEq ↦
      hy ((sameOutside_iff_eq_update x y i).mp (Function.eq_update_iff.mp hEq).2)
    simp [hyσ]

/-- For finite spins and positive single-site conditioning fibers, the Gibbs row at `x` draws
a site from `q` and replaces its spin using the normalized `π`-masses on that fiber. -/
def gibbsSamplerRow (q : PMF Λ) (π : PMF (Λ → S))
    (hπ : HasPositiveGibbsCoordinateMarginals π) (x : Λ → S) : PMF (Λ → S) :=
  q.bind fun i ↦ gibbsCoordinateUpdatePMF π x i (hπ x i)

/-- For finite spins and positive single-site conditioning fibers, the Gibbs matrix entry from
`x` to `y` is the mass assigned to `y` by the normalized Gibbs row at `x`. -/
theorem gibbsSamplerMatrix_eq_row
    (q : PMF Λ) (π : PMF (Λ → S)) (hπ : HasPositiveGibbsCoordinateMarginals π)
    (x y : Λ → S) :
    gibbsSamplerMatrix q π x y = gibbsSamplerRow q π hπ x y := by
  simp [gibbsSamplerMatrix, gibbsSamplerRow, PMF.bind_apply, gibbsCoordinateUpdatePMF_apply]

/-- For finite spins and nonvanishing single-site conditioning fibers, each row of the Gibbs
sampler transition matrix sums to one. -/
theorem gibbsSamplerMatrix_isStochasticMatrix
    (q : PMF Λ) (π : PMF (Λ → S)) (hπ : HasPositiveGibbsCoordinateMarginals π) :
    IsStochasticMatrix (gibbsSamplerMatrix q π) := by
  intro x
  calc
    ∑' y : Λ → S, gibbsSamplerMatrix q π x y = ∑' y : Λ → S, gibbsSamplerRow q π hπ x y := by
      exact tsum_congr (gibbsSamplerMatrix_eq_row q π hπ x)
    _ = 1 := (gibbsSamplerRow q π hπ x).tsum_coe

/-- For finite spins and nonvanishing single-site conditioning fibers, the Gibbs sampler kernel
on the top measurable space is a Markov kernel. -/
theorem gibbsSamplerKernel_isMarkovKernel
    (q : PMF Λ) (π : PMF (Λ → S)) (hπ : HasPositiveGibbsCoordinateMarginals π) :
    IsMarkovKernel (gibbsSamplerKernel q π) :=
  @discreteMatrixKernel_isMarkovKernel _ _ ⊤ ⊤ _ _
    (gibbsSamplerMatrix_isStochasticMatrix q π hπ)

end ProbabilityTheory
