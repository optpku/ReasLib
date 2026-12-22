/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Ising model on a finite graph

An Ising configuration assigns a spin in `{-1, 1}` to each vertex. The
Hamiltonian counts edges whose endpoint spins disagree, and normalizing the
Boltzmann weights gives positive mass to every configuration. The module defines
a proposal that flips the spin at a uniformly chosen site, expresses the resulting
energy change in terms of its neighbors, and gives the logistic formula for
the single-site conditional probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open scoped BigOperators ENNReal

noncomputable section

universe u

namespace ProbabilityTheory.Ising

variable {Λ : Type u} [Fintype Λ] [DecidableEq Λ]

/-- An Ising spin is a sign that is constrained to take only the values `-1` and `1`. -/
abbrev Spin : Type :=
  { s : SignType // s ≠ 0 }

/-- An Ising configuration assigns a spin to every site of `Λ`. -/
abbrev Configuration (Λ : Type u) : Type u :=
  Λ → Spin

-- Proof sketch: `σ.1` is a nonzero sign, and negation on `SignType` preserves nonzeroness on the
-- two-point subset `{ -1, 1 }`.
private theorem spin_neg_ne_zero (σ : Spin) : (-σ.1 : SignType) ≠ 0 := by
  -- Negation preserves the nonzeroness that defines the Ising-spin subtype.
  simpa using σ.2

/-- Reversing an Ising spin exchanges `1` and `-1`. -/
@[expose] def flipSpin (σ : Spin) : Spin :=
  ⟨-σ.1, by as_aux_lemma => exact spin_neg_ne_zero σ⟩

/-- The configuration obtained from `x` by reversing the spin at the site `i`. -/
@[expose] def flipAt (x : Configuration Λ) (i : Λ) : Configuration Λ :=
  Function.update x i (flipSpin (x i))

variable (G : SimpleGraph Λ) [DecidableRel G.Adj]

/-- The local Ising energy at the site `i` is half the number of neighboring spins that disagree
with the spin at `i`. -/
@[expose] def localEnergy (x : Configuration Λ) (i : Λ) : ℝ :=
  ∑ j, if G.Adj i j ∧ x i ≠ x j then (1 / 2 : ℝ) else 0

/-- The Hamiltonian of a finite Ising configuration is the sum of all local energies. -/
@[expose] def hamiltonian (x : Configuration Λ) : ℝ :=
  ∑ i, localEnergy G x i

/-- The unnormalized Boltzmann weight of the Ising configuration `x` at inverse temperature `β`. -/
@[expose] def boltzmannWeight (β : ℝ) (x : Configuration Λ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * hamiltonian G x))

section

omit [DecidableEq Λ]

/-- The neighbor-interaction sum
`∑_{j : j ∼ i} (1_{x(j) ≠ σ} - 1 / 2)` appearing in the single-site Ising conditional law. -/
@[expose] def neighborBias (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (x : Configuration Λ) (i : Λ) (σ : Spin) : ℝ :=
  ∑ j, if G.Adj i j then ((if x j ≠ σ then (1 : ℝ) else 0) - (1 / 2 : ℝ)) else 0

/-- The single-site conditional probability of resetting the spin at `i` to `σ` in the finite
Ising model with inverse temperature `β`. -/
@[expose] def conditionalProbability (β : ℝ) (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (x : Configuration Λ) (i : Λ) (σ : Spin) : ℝ :=
  (1 + Real.exp (2 * β * neighborBias G x i σ))⁻¹

/-- The single-site Ising conditional law is the logistic expression determined by the neighboring
spins. -/
theorem conditionalProbability_eq_logistic
    (β : ℝ) (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (x : Configuration Λ) (i : Λ) (σ : Spin) :
    conditionalProbability β G x i σ =
      (1 + Real.exp (2 * β * ∑ j, if G.Adj i j then
        ((if x j ≠ σ then (1 : ℝ) else 0) - (1 / 2 : ℝ)) else 0))⁻¹ :=
  rfl

private def positiveSpin : Spin :=
  ⟨1, by decide⟩

private theorem boltzmannWeight_tsum_ne_zero
    (G : SimpleGraph Λ) [DecidableRel G.Adj] (β : ℝ) :
    (∑' x : Configuration Λ, boltzmannWeight G β x) ≠ 0 := by
  classical
  let x : Configuration Λ := fun _ ↦ positiveSpin
  have hx : boltzmannWeight G β x ≠ 0 := by
    simp [boltzmannWeight, ENNReal.ofReal_eq_zero, Real.exp_pos]
  have hle : boltzmannWeight G β x ≤
      ∑' y : Configuration Λ, boltzmannWeight G β y := by
    simpa [tsum_fintype] using
      Finset.single_le_sum (fun y hy ↦ bot_le) (Finset.mem_univ x)
  intro hsum
  exact hx (le_antisymm (hsum ▸ hle) bot_le)

private theorem boltzmannWeight_tsum_ne_top
    (G : SimpleGraph Λ) [DecidableRel G.Adj] (β : ℝ) :
    (∑' x : Configuration Λ, boltzmannWeight G β x) ≠ ∞ := by
  classical
  simpa [tsum_fintype] using
    (ENNReal.sum_ne_top.2 fun x hx ↦ by simp [boltzmannWeight] :
      ∑ x ∈ (Finset.univ : Finset (Configuration Λ)), boltzmannWeight G β x ≠
        ∞)

/-- The finite Ising Boltzmann distribution at inverse temperature `β`, obtained by normalizing
the Boltzmann weight `x ↦ exp (-β H(x))`. -/
@[expose] def boltzmannPMF
    (G : SimpleGraph Λ) [DecidableRel G.Adj] (β : ℝ) : PMF (Configuration Λ) :=
  PMF.normalize (boltzmannWeight G β)
    (by as_aux_lemma => exact boltzmannWeight_tsum_ne_zero G β)
    (by as_aux_lemma => exact boltzmannWeight_tsum_ne_top G β)

/-- Every configuration has nonzero mass under the finite Ising Boltzmann law. -/
theorem boltzmannPMF_apply_ne_zero
    (β : ℝ) (G : SimpleGraph Λ) [DecidableRel G.Adj] (x : Configuration Λ) :
    boltzmannPMF G β x ≠ 0 := by
  rw [boltzmannPMF, PMF.normalize_apply]
  refine mul_ne_zero ?_ ?_
  · simp [boltzmannWeight, ENNReal.ofReal_eq_zero, Real.exp_pos]
  · exact ENNReal.inv_ne_zero.mpr (boltzmannWeight_tsum_ne_top G β)

end

variable [Nonempty Λ]

/-- The single-spin-flip proposal matrix chooses a site uniformly and proposes the configuration
obtained by reversing the spin at that site. -/
@[expose] def proposalMatrix (x y : Configuration Λ) : ℝ≥0∞ :=
  ∑ i, if y = flipAt x i then (Fintype.card Λ : ℝ≥0∞)⁻¹ else 0

/-- Every Ising spin is either `1` or `-1`. -/
private lemma spin_eq_one_or_eq_neg_one (σ : Spin) : σ.1 = 1 ∨ σ.1 = -1 := by
  -- The excluded middle branch `σ.1 = 0` is ruled out by the subtype condition.
  rcases SignType.trichotomy σ.1 with hneg | hzero | hpos
  · exact Or.inr hneg
  · exact False.elim (σ.2 hzero)
  · exact Or.inl hpos

/-- On the two-point Ising-spin space, being different from the flipped
spin is the same as being equal to the original spin. -/
lemma ne_flipSpin_iff_eq {σ τ : Spin} : τ ≠ flipSpin σ ↔ τ = σ := by
  -- Reduce both spins to the concrete values `1` and `-1`, then simplify the subtype equality.
  rcases spin_eq_one_or_eq_neg_one σ with hσ | hσ <;>
    rcases spin_eq_one_or_eq_neg_one τ with hτ | hτ <;>
    simp [flipSpin, hσ, hτ, Subtype.ext_iff]

/-- Flipping an Ising spin never fixes it. -/
lemma flipSpin_ne_self (σ : Spin) : flipSpin σ ≠ σ := by
  -- The two Ising spins are `1` and `-1`, so negation swaps them.
  rcases spin_eq_one_or_eq_neg_one σ with hσ | hσ <;>
    simp [flipSpin, hσ, Subtype.ext_iff]

omit [Nonempty Λ] in
/-- The energy change at the flipped site is the negative sum of the centered disagreement
indicators over its neighbors. -/
private lemma localEnergy_flipAt_self_eq
    (x : Configuration Λ) (i : Λ) :
    localEnergy G (flipAt x i) i - localEnergy G x i =
      -∑ j, if G.Adj j i then (if x j ≠ x i then (1 : ℝ) else 0) - (1 / 2 : ℝ) else 0 := by
  -- Rewrite the difference as a sum of pointwise changes and simplify each neighbor term.
  rw [localEnergy, localEnergy, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj j i
  · have hadji : G.Adj i j := (G.adj_comm j i).mp hadj
    have hji : j ≠ i := G.ne_of_adj hadj
    by_cases hneq : x j ≠ x i
    · have hflip : ¬ flipSpin (x i) ≠ x j := by
        intro hflipNe
        exact hneq <|
          (ne_flipSpin_iff_eq (σ := x i) (τ := x j)).mp (by simpa [ne_comm] using hflipNe)
      -- For a disagreeing neighbor, the flip removes the disagreement at `i`.
      have hneq' : x i ≠ x j := by simpa [ne_comm] using hneq
      simp [flipAt, hadj, hadji, hji, hneq, hneq', hflip]
      norm_num
    · have hflip : flipSpin (x i) ≠ x j := by
        have hxij : x i = x j := (by simpa [not_ne_iff] using hneq : x j = x i).symm
        simpa [hxij] using (flipSpin_ne_self (x j))
      -- For an agreeing neighbor, the flip creates the disagreement at `i`.
      have hxij : x i = x j := (by simpa [not_ne_iff] using hneq : x j = x i).symm
      simp [flipAt, hadj, hadji, hji, hxij, flipSpin_ne_self]
  · have hadji : ¬ G.Adj i j := by
      simpa [G.adj_comm i j] using hadj
    -- Non-neighbors contribute nothing before or after the flip.
    simp [hadj, hadji]

omit [Nonempty Λ] in
/-- Away from the flipped site, only the edge touching the flipped site
can change the local energy. -/
private lemma localEnergy_flipAt_of_ne_eq
    (x : Configuration Λ) (i k : Λ) (hki : k ≠ i) :
    localEnergy G (flipAt x i) k - localEnergy G x k =
      if G.Adj k i then -((if x k ≠ x i then (1 : ℝ) else 0) - (1 / 2 : ℝ)) else 0 := by
  -- First isolate the unique summand `j = i`; all other neighbors of `k` are unchanged.
  rw [localEnergy, localEnergy, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ j,
          ((if G.Adj k j ∧ (flipAt x i) k ≠ (flipAt x i) j then (1 / 2 : ℝ) else 0) -
            (if G.Adj k j ∧ x k ≠ x j then (1 / 2 : ℝ) else 0)) =
        ((if G.Adj k i ∧ (flipAt x i) k ≠ (flipAt x i) i then (1 / 2 : ℝ) else 0) -
          (if G.Adj k i ∧ x k ≠ x i then (1 / 2 : ℝ) else 0)) := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j _ hji
      have hk : (flipAt x i) k = x k := by
        simp [flipAt, hki]
      have hj : (flipAt x i) j = x j := by
        simp [flipAt, hji]
      -- Away from `i`, both endpoint spins are unchanged, so the summand cancels.
      simp [hk, hj]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hsum]
  by_cases hneq : x k ≠ x i
  · have hflip : ¬ x k ≠ flipSpin (x i) := by
      intro hkflip
      exact hneq ((ne_flipSpin_iff_eq (σ := x i) (τ := x k)).mp hkflip)
    -- If `k` disagrees with `i`, then the flip destroys the only affected disagreement.
    simp [flipAt, hki, hneq, hflip]
    by_cases hAdj : G.Adj k i
    · simp [hAdj]
      norm_num
    · simp [hAdj]
  · have hflip : x k ≠ flipSpin (x i) := by
      have hxik : x i = x k := (by simpa [not_ne_iff] using hneq : x k = x i).symm
      simpa [hxik, ne_comm] using (flipSpin_ne_self (x k))
    -- If `k` agrees with `i`, then the flip creates the only affected disagreement.
    have hxik : x i = x k := (by simpa [not_ne_iff] using hneq : x k = x i).symm
    have hflipSelf : x k ≠ flipSpin (x k) := by
      simpa [ne_comm] using (flipSpin_ne_self (x k))
    simp [flipAt, hki, hxik, hflipSelf]

variable [Nonempty Λ]

-- Proof sketch: only the energy contributions involving the flipped site and its neighbors change;
-- expanding those local terms yields the stated signed sum over neighboring disagreements.
/-- Flipping the spin at a site changes the Hamiltonian by the signed sum over its neighboring
disagreements. -/
theorem hamiltonian_flip_difference_eq
    (x : Configuration Λ) (i : Λ) :
    hamiltonian G (flipAt x i) - hamiltonian G x =
      -2 *
        ∑ j, if G.Adj j i then (if x j ≠ x i then (1 : ℝ) else 0) - (1 / 2 : ℝ) else 0 := by
  let Δ : Λ → ℝ :=
    fun j ↦ if G.Adj j i then (if x j ≠ x i then (1 : ℝ) else 0) - (1 / 2 : ℝ) else 0
  -- Expand the Hamiltonian difference into local-energy differences and split off the site `i`.
  rw [hamiltonian, hamiltonian, ← Finset.sum_sub_distrib]
  have hsplit :=
    Finset.sum_erase_add Finset.univ
      (fun k ↦ localEnergy G (flipAt x i) k - localEnergy G x k) (Finset.mem_univ i)
  rw [add_comm] at hsplit
  rw [← hsplit]
  have hothers :
      Finset.sum (Finset.univ.erase i)
          (fun k ↦ localEnergy G (flipAt x i) k - localEnergy G x k) =
        Finset.sum (Finset.univ.erase i) (fun k ↦ -(Δ k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    -- Off the flipped site, the local-energy change is exactly the negated bias contribution.
    rw [localEnergy_flipAt_of_ne_eq (G := G) x i k hki]
    by_cases hAdj : G.Adj k i <;> by_cases hEq : x k = x i <;> simp [Δ, hAdj, hEq]
  have hdiag : Δ i = 0 := by
    -- The loopless condition removes the diagonal term from the bias sum.
    simp [Δ]
  have hothers_univ :
      Finset.sum (Finset.univ.erase i) (fun k ↦ -(Δ k)) =
        Finset.sum Finset.univ (fun k ↦ -(Δ k)) := by
    have hsplitΔ :=
      Finset.sum_erase_add Finset.univ (fun k ↦ -(Δ k)) (Finset.mem_univ i)
    rw [add_comm] at hsplitΔ
    simp [hdiag]
  -- The site `i` contributes `-∑ Δ`, and every other site contributes the remaining `-Δ` term.
  calc
    (localEnergy G (flipAt x i) i - localEnergy G x i) +
        Finset.sum (Finset.univ.erase i)
          (fun k ↦ localEnergy G (flipAt x i) k - localEnergy G x k)
      =
        (-(∑ j, Δ j)) + Finset.sum (Finset.univ.erase i) (fun k ↦ -(Δ k)) := by
          rw [localEnergy_flipAt_self_eq (G := G) x i, hothers]
    _ = (-(∑ j, Δ j)) + Finset.sum Finset.univ (fun k ↦ -(Δ k)) := by rw [hothers_univ]
    _ = (-(∑ j, Δ j)) + -(∑ k, Δ k) := by rw [Finset.sum_neg_distrib]
    _ = -2 * ∑ j, Δ j := by ring
    _ =
        -2 *
          ∑ j, if G.Adj j i then (if x j ≠ x i then (1 : ℝ) else 0) - (1 / 2 : ℝ) else 0 := by
          simp [Δ]

end ProbabilityTheory.Ising
