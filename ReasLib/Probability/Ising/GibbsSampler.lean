/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import ReasLib.Probability.GibbsSampler
public import ReasLib.Probability.Ising
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gibbs sampling for the finite Ising model

Every single-site conditioning fiber has positive mass under the Ising Boltzmann
law. A Gibbs update changes only the selected spin, with a logistic conditional
probability determined by its neighbors. On a nonempty site space, the transition
matrix for a uniformly chosen update site averages these single-site transition
weights.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open scoped BigOperators Classical ENNReal

noncomputable section

universe u

namespace ProbabilityTheory.Ising

variable {Λ : Type u} [Fintype Λ]

/-- Every single-site conditioning fiber has positive mass under the finite Ising
Boltzmann law. -/
theorem boltzmannPMF_hasPositiveGibbsCoordinateMarginals
    (β : ℝ) (G : SimpleGraph Λ) [DecidableRel G.Adj] :
    HasPositiveGibbsCoordinateMarginals (boltzmannPMF G β) := by
  apply hasPositiveGibbsCoordinateMarginals_of_apply_ne_zero
  intro x
  exact boltzmannPMF_apply_ne_zero β G x

/-- Every Ising spin is either `σ` or `flipSpin σ`. -/
private lemma eq_or_eq_flipSpin (σ τ : Spin) : τ = σ ∨ τ = flipSpin σ := by
  -- There are only two Ising spins, so excluding `σ` forces the flipped value.
  by_cases hτ : τ = σ
  · exact Or.inl hτ
  · right
    by_contra hflip
    exact hτ ((ne_flipSpin_iff_eq (σ := σ) (τ := τ)).mp hflip)

/-- Summing over `Spin` is the same as summing over the pair
`σ, flipSpin σ`. -/
private lemma sum_spin_eq_self_add_flip {α : Type*} [AddCommMonoid α]
    (f : Spin → α) (σ : Spin) :
    ∑ τ : Spin, f τ = f σ + f (flipSpin σ) := by
  classical
  have huniv : (Finset.univ : Finset Spin) = {σ, flipSpin σ} := by
    -- Membership in `Finset.univ` is equivalent to being one of the two Ising spins.
    ext τ
    simp [eq_or_eq_flipSpin (σ := σ) (τ := τ)]
  rw [huniv, Finset.sum_insert]
  · simp
  · simpa [eq_comm] using flipSpin_ne_self σ

omit [Fintype Λ] in
/-- Flipping the updated configuration at `i` is the same as replacing
that coordinate by the flipped spin. -/
private lemma flipAt_update_eq [DecidableEq Λ]
    (x : Configuration Λ) (i : Λ) (σ : Spin) :
    flipAt (Function.update x i σ) i =
      Function.update x i (flipSpin σ) := by
  -- Both single-site update operations agree away from `i` and send `i` to `flipSpin σ`.
  ext j
  by_cases hji : j = i
  · subst hji
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne, hji]

variable (β : ℝ) (G : SimpleGraph Λ) [DecidableRel G.Adj]

/-- The energy difference between the two Ising configurations in one
Gibbs fiber is `2 * neighborBias G x i σ`. -/
private lemma hamiltonian_update_difference_eq_neighborBias
    (x : Configuration Λ) (i : Λ) (σ : Spin) :
    hamiltonian G (Function.update x i σ) -
      hamiltonian G (Function.update x i (flipSpin σ)) =
        2 * neighborBias G x i σ := by
  classical
  have : Nonempty Λ := ⟨i⟩
  have hflip :=
    hamiltonian_flip_difference_eq G
      (Function.update x i σ) i
  rw [flipAt_update_eq x i σ] at hflip
  have hbias :
      ∑ j,
        (if G.Adj j i then
          ((if Function.update x i σ j ≠
              Function.update x i σ i then
              (1 : ℝ)
            else 0) - (1 / 2 : ℝ))
        else 0)
        = neighborBias G x i σ := by
    -- Away from `i`, the update matches `x`, and the diagonal term vanishes.
    unfold neighborBias
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update_of_ne, hji, G.adj_comm]
  rw [hbias] at hflip
  -- Reorient the flip-difference identity to match the Gibbs-fiber ordering.
  linarith

/-- The single-site Gibbs transition weight for the Ising Boltzmann law
is the logistic conditional probability on the update fiber and zero elsewhere. -/
theorem gibbsCoordinateTransitionWeight_eq_conditional
    (x y : Configuration Λ) (i : Λ) :
    gibbsCoordinateTransitionWeight (boltzmannPMF G β) x i y =
      if y = Function.update x i (y i) then
        ENNReal.ofReal (conditionalProbability β G x i (y i))
      else
        0 := by
  classical
  rw [gibbsCoordinateTransitionWeight]
  by_cases hy : y = Function.update x i (y i)
  · simp only [ite_eq_left hy]
    let σ : Spin := y i
    have hyσ : y = Function.update x i σ := by
      simpa [σ] using hy
    have hcore :
        boltzmannPMF G β (Function.update x i σ) /
            gibbsCoordinateMarginal (boltzmannPMF G β) x i =
          ENNReal.ofReal (conditionalProbability β G x i σ) := by
      have hmarg :
          gibbsCoordinateMarginal (boltzmannPMF G β) x i =
            boltzmannPMF G β (Function.update x i σ) +
              boltzmannPMF G β (Function.update x i (flipSpin σ)) := by
        -- The one-site Ising fiber contains exactly the two spins `σ` and `flipSpin σ`.
        rw [gibbsCoordinateMarginal, tsum_fintype]
        simpa [σ] using
          (sum_spin_eq_self_add_flip
            (f := fun τ : Spin ↦
              boltzmannPMF G β (Function.update x i τ)) σ)
      let Z : ℝ≥0∞ := ∑' z : Configuration Λ, boltzmannWeight G β z
      let a : ℝ := Real.exp (-β * hamiltonian G (Function.update x i σ))
      let b : ℝ := Real.exp
        (-β * hamiltonian G (Function.update x i (flipSpin σ)))
      have ha_pos : 0 < a := by
        exact Real.exp_pos _
      have hb_pos : 0 < b := by
        exact Real.exp_pos _
      have hZinv_ne_zero : Z⁻¹ ≠ 0 := by
        intro hzero
        apply boltzmannPMF_apply_ne_zero β G (Function.update x i σ)
        rw [boltzmannPMF, PMF.normalize_apply]
        change _ * Z⁻¹ = 0
        rw [hzero, mul_zero]
      have hZinv_ne_top : Z⁻¹ ≠ ∞ := by
        apply ENNReal.inv_ne_top.mpr
        intro hzero
        have hw := ENNReal.tsum_eq_zero.mp hzero (Function.update x i σ)
        exact (ENNReal.ofReal_pos.mpr ha_pos).ne' hw
      have hmass :
          boltzmannPMF G β (Function.update x i σ) = ENNReal.ofReal a * Z⁻¹ := by
        simp [boltzmannPMF, PMF.normalize_apply, boltzmannWeight, Z, a]
      have hmassFlip :
          boltzmannPMF G β (Function.update x i (flipSpin σ)) =
            ENNReal.ofReal b * Z⁻¹ := by
        simp [boltzmannPMF, PMF.normalize_apply, boltzmannWeight, Z, b]
      rw [hmarg, hmass, hmassFlip, ← add_mul]
      rw [ENNReal.mul_div_mul_right _ _ hZinv_ne_zero hZinv_ne_top]
      have hden_pos : 0 < a + b := add_pos ha_pos hb_pos
      rw [← ENNReal.ofReal_add ha_pos.le hb_pos.le, ← ENNReal.ofReal_div_of_pos hden_pos]
      have hratio :
          a / (a + b) = conditionalProbability β G x i σ := by
        let e : ℝ :=
          Real.exp
            (β *
              (hamiltonian G (Function.update x i σ) -
                hamiltonian G (Function.update x i (flipSpin σ))))
        have hratioExp : b / a = e := by
          -- The ratio of the two Boltzmann weights is determined by the energy difference.
          dsimp [a, b, e]
          rw [← Real.exp_sub]
          congr 1
          ring
        have hb_eq : b = a * e := by
          calc
            b = e * a := (div_eq_iff ha_pos.ne').mp hratioExp
            _ = a * e := by ring
        have hsum : a + b = a * (1 + e) := by
          rw [hb_eq]
          ring
        have hdiff :
            β *
                (hamiltonian G (Function.update x i σ) -
                  hamiltonian G (Function.update x i (flipSpin σ))) =
              2 * β * neighborBias G x i σ := by
          rw [hamiltonian_update_difference_eq_neighborBias (G := G) (x := x) (i := i) (σ := σ)]
          ring
        -- Rewrite the Boltzmann ratio into the logistic expression from the textbook.
        calc
          a / (a + b) = a / (a * (1 + e)) := by rw [hsum]
          _ = (1 + e)⁻¹ := by
            calc
              a / (a * (1 + e)) = (a * 1) / (a * (1 + e)) := by ring
              _ = 1 / (1 + e) := by rw [mul_div_mul_left _ _ ha_pos.ne']
              _ = (1 + e)⁻¹ := by simp [one_div]
          _ = (1 + Real.exp (2 * β * neighborBias G x i σ))⁻¹ := by
            have heq : e = Real.exp (2 * β * neighborBias G x i σ) := by
              simp [e, hdiff]
            rw [heq]
          _ = conditionalProbability β G x i σ := by
            rw [conditionalProbability]
      exact congrArg ENNReal.ofReal hratio
    rw [← hyσ] at hcore
    simpa [σ] using hcore
  · simp only [ite_eq_right hy]

-- Proof sketch: rewrite with `gibbsSamplerMatrix_apply`, use that `PMF.uniformOnFintype Λ` gives
-- mass `(card Λ)⁻¹` to each site, and simplify the resulting single-site Gibbs ratio to the
-- logistic conditional law using positivity of the Ising Boltzmann weights.
/-- The uniform-site Gibbs sampler matrix on a finite nonempty Ising site space
gives the uniform average of the supported single-site logistic probabilities. -/
theorem gibbsSamplerMatrix_apply
    [Nonempty Λ]
    (x y : Configuration Λ) :
    gibbsSamplerMatrix
        (PMF.uniformOnFintype Λ)
        (boltzmannPMF G β)
        x y =
      (Fintype.card Λ : ℝ≥0∞)⁻¹ *
        ∑ i : Λ,
          if y = Function.update x i (y i) then
            ENNReal.ofReal (conditionalProbability β G x i (y i))
          else
            0 := by
  -- Reduce the Gibbs-sampler matrix to its pointwise single-site transition weights.
  rw [ProbabilityTheory.gibbsSamplerMatrix_apply, tsum_fintype]
  simp_rw [PMF.uniformOnFintype_apply, gibbsCoordinateTransitionWeight_eq_conditional]
  -- The uniform site mass factors out of the finite sum.
  rw [← Finset.mul_sum]

end ProbabilityTheory.Ising
