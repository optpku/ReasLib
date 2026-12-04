/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet energy and effective conductance

The Dirichlet energy of a potential is half the sum over ordered vertex pairs of
the conductance times the squared potential difference. Effective conductance is
the infimum of this energy among finite-energy potentials that are zero on one
boundary set and one on the other.

On finite networks all potentials have finite energy. Reindexing the vertices or
adjoining isolated vertices preserves the effective conductance between the
corresponding boundary sets.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped BigOperators ENNReal

noncomputable section

universe u

namespace ProbabilityTheory.Dirichlet

/-- The Dirichlet energy of a potential is half the real sum over ordered vertex pairs of the
conductance converted to a real number times the squared potential difference. -/
@[expose] def energy {E : Type u} (C : E → E → ℝ≥0∞) (u : E → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∑' e : E × E, (C e.1 e.2).toReal * (u e.1 - u e.2) ^ (2 : ℕ)

/-- On a finite vertex type, Dirichlet energy is half the ordered double sum of the
conductances converted to real numbers times the squared potential differences. -/
theorem energy_eq_sum {E : Type u} [Fintype E] (C : E → E → ℝ≥0∞) (u : E → ℝ) :
    energy C u =
      (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (C x y).toReal * (u x - u y) ^ (2 : ℕ) := by
  rw [energy, tsum_fintype, Fintype.sum_prod_type]

/-- A potential has finite Dirichlet energy when its weighted squared differences are summable
over all ordered vertex pairs. -/
@[expose] def HasFiniteEnergy {E : Type u} (C : E → E → ℝ≥0∞) (u : E → ℝ) : Prop :=
  Summable (fun e : E × E ↦ (C e.1 e.2).toReal * (u e.1 - u e.2) ^ (2 : ℕ))

/-- Finite Dirichlet energy is equivalent to summability of the ordered-pair energy series. -/
theorem hasFiniteEnergy_iff {E : Type u} (C : E → E → ℝ≥0∞) (u : E → ℝ) :
    HasFiniteEnergy C u ↔
      Summable (fun e : E × E ↦ (C e.1 e.2).toReal * (u e.1 - u e.2) ^ (2 : ℕ)) := by
  rfl

/-- The effective conductance between two boundary sets is the infimum of the Dirichlet energies
of finite-energy potentials equal to zero on `A0` and one on `A1`. -/
@[expose] def effectiveConductance {E : Type u}
    (C : E → E → ℝ≥0∞) (A0 A1 : Set E) : ℝ :=
  sInf <|
    energy C ''
      {u : E → ℝ |
        HasFiniteEnergy C u ∧
          Set.EqOn u (fun _ : E ↦ 0) A0 ∧ Set.EqOn u (fun _ : E ↦ 1) A1}

/-- Effective conductance is the real infimum of the energy values attained by finite-energy
potentials that are zero on `A0` and one on `A1`. -/
theorem effectiveConductance_def {E : Type u}
    (C : E → E → ℝ≥0∞) (A0 A1 : Set E) :
    effectiveConductance C A0 A1 =
      (sInf <|
        energy C ''
          {u : E → ℝ |
            HasFiniteEnergy C u ∧
              Set.EqOn u (fun _ : E ↦ 0) A0 ∧ Set.EqOn u (fun _ : E ↦ 1) A1}) := rfl

end ProbabilityTheory.Dirichlet
