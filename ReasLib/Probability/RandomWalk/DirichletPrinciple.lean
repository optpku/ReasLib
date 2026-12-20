/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Dirichlet
public import ReasLib.Optimization.NetworkFlow.Energy
public import ReasLib.Optimization.NetworkFlow.Ohmic
public import ReasLib.Probability.RandomWalk.Conductance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Dirichlet principle on finite networks

An electrical potential with boundary values zero and one minimizes the
Dirichlet energy among potentials with those values. Its energy equals the net
outward current through the boundary at voltage one, identifying that current
with effective conductance when the two boundary sets are disjoint and nonempty.

Rayleigh monotonicity then follows by comparing the energies for each admissible
potential under a pointwise increase in conductances.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped BigOperators ENNReal

universe u

namespace ProbabilityTheory.Dirichlet

variable {E : Type u} [Fintype E]
variable {C C' : E → E → ℝ≥0∞}
variable {A0 A1 : Set E} {u u' : E → ℝ}

/-- On a finite network, an electrical potential equal to zero on `A0` and one on `A1` has
Dirichlet energy equal to its net outward current on `A1`. -/
private theorem netFlowOnSet_electricalCurrent_eq_energy
    (hu : IsElectricalPotential C (A0 ∪ A1) u)
    (hu0 : Set.EqOn u (fun _ : E ↦ 0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ 1) A1) :
    netFlowOnSet (electricalCurrent C u) A1 = energy C u := by
  have hflow := (isElectricalPotential_iff C (A0 ∪ A1) u).mp hu
  have hidentity := hflow.potentialDiff_mul_netFlowOnSet_eq_energy hu0 hu1
  calc
    netFlowOnSet (electricalCurrent C u) A1
        = (1 - 0) * netFlowOnSet (electricalCurrent C u) A1 := by
            ring
    _ = (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (u x - u y) * electricalCurrent C u x y := by
          simpa using hidentity
    _ = energy C u := by
          -- Unfold the induced current once so the edge contribution is the square term.
          simp only [energy_eq_sum]
          refine congrArg ((1 / 2 : ℝ) * ·) ?_
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [electricalCurrent_apply]
          ring

/-- Expanding the energy of `u + w` separates the base, mixed, and error
terms. -/
private theorem energy_add_decomposition
    (C : E → E → ℝ≥0∞) (u w : E → ℝ) :
    energy C (fun x ↦ u x + w x) =
      energy C u +
        (∑ x : E, ∑ y : E, (w x - w y) * electricalCurrent C u x y) +
        energy C w := by
  -- Move the factor `1 / 2` inside the sums, prove the edgewise identity, then regroup the sums.
  calc
    energy C (fun x ↦ u x + w x)
        = ∑ x : E, ∑ y : E,
            (1 / 2 : ℝ) * ((C x y).toReal * ((u x + w x) - (u y + w y)) ^ (2 : ℕ)) := by
              simp only [energy_eq_sum]
              simp_rw [Finset.mul_sum]
    _ = ∑ x : E, ∑ y : E,
          ((1 / 2 : ℝ) * ((C x y).toReal * (u x - u y) ^ (2 : ℕ)) +
            (w x - w y) * electricalCurrent C u x y +
            (1 / 2 : ℝ) * ((C x y).toReal * (w x - w y) ^ (2 : ℕ))) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [electricalCurrent_apply]
              ring
    _ = (∑ x : E, ∑ y : E, (1 / 2 : ℝ) * ((C x y).toReal * (u x - u y) ^ (2 : ℕ))) +
          (∑ x : E, ∑ y : E, (w x - w y) * electricalCurrent C u x y) +
          ∑ x : E, ∑ y : E, (1 / 2 : ℝ) * ((C x y).toReal * (w x - w y) ^ (2 : ℕ)) := by
            simp_rw [Finset.sum_add_distrib]
    _ = energy C u +
          (∑ x : E, ∑ y : E, (w x - w y) * electricalCurrent C u x y) +
          energy C w := by
            simp only [energy_eq_sum]
            simp_rw [Finset.mul_sum]

/-- Every Dirichlet energy is nonnegative because it is a weighted sum of
squares with nonnegative coefficients. -/
private theorem energy_nonneg (C : E → E → ℝ≥0∞) (u : E → ℝ) :
    0 ≤ energy C u := by
  -- Each edge contributes a nonnegative coefficient times a square.
  simp only [energy_eq_sum]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun x _ ↦ ?_
  refine Finset.sum_nonneg fun y _ ↦ ?_
  exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- On a finite network, an electrical potential equal to zero on `A0` and one on `A1` minimizes
Dirichlet energy among potentials with those unit boundary values. -/
theorem energy_le_of_electricalPotential
    {v : E → ℝ} (hu : IsElectricalPotential C (A0 ∪ A1) u)
    (hu0 : Set.EqOn u (fun _ : E ↦ 0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ 1) A1)
    (hv0 : Set.EqOn v (fun _ : E ↦ 0) A0)
    (hv1 : Set.EqOn v (fun _ : E ↦ 1) A1) :
    energy C u ≤ energy C v := by
  let w : E → ℝ := fun x ↦ v x - u x
  have hw0 : Set.EqOn w (fun _ : E ↦ 0) A0 := by
    intro x hx
    simp [w, hu0 hx, hv0 hx]
  have hw1 : Set.EqOn w (fun _ : E ↦ 0) A1 := by
    intro x hx
    simp [w, hu1 hx, hv1 hx]
  have hflow := (isElectricalPotential_iff C (A0 ∪ A1) u).mp hu
  have hcross_half := hflow.potentialDiff_mul_netFlowOnSet_eq_energy hw0 hw1
  have hcross :
      ∑ x : E, ∑ y : E, (w x - w y) * electricalCurrent C u x y = 0 := by
    have hhalf :
        (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (w x - w y) * electricalCurrent C u x y = 0 := by
      simpa using hcross_half.symm
    linarith
  have hw_nonneg : 0 ≤ energy C w := energy_nonneg C w
  have hv_eq : v = fun x ↦ u x + w x := by
    funext x
    simp [w]
  -- Expand `v = u + w`, kill the mixed term by conservation of energy, and keep the nonnegative
  -- remainder.
  rw [hv_eq, energy_add_decomposition]
  rw [hcross]
  linarith

/-- Pointwise smaller conductances give no greater Dirichlet energy for any fixed potential
when both networks have finite outgoing conductance at every vertex. -/
private theorem energy_mono_of_conductance_le
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (_hC'_finite : ∀ x : E, conductance C' x < ∞)
    (hCC' : ∀ x y : E, C' x y ≤ C x y) (u : E → ℝ) :
    energy C' u ≤ energy C u := by
  -- Row finiteness keeps every edge conductance finite, so `ENNReal.toReal`
  -- preserves the pointwise order before we compare the weighted square sums.
  have hC_edge_finite : ∀ x y : E, C x y ≠ ∞ := by
    intro x y
    have hxy_le : C x y ≤ conductance C x := by
      simpa [conductance] using (ENNReal.le_tsum y : C x y ≤ ∑' z : E, C x z)
    exact ne_of_lt (lt_of_le_of_lt hxy_le (hC_finite x))
  simp only [energy_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (1 / 2 : ℝ))
  refine Finset.sum_le_sum fun x _ ↦ ?_
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hcoeff : (C' x y).toReal ≤ (C x y).toReal :=
    ENNReal.toReal_mono (hC_edge_finite x y) (hCC' x y)
  have hsquare_nonneg : 0 ≤ (u x - u y) ^ (2 : ℕ) := sq_nonneg (u x - u y)
  exact mul_le_mul_of_nonneg_right hcoeff hsquare_nonneg

/-- On a finite network with disjoint nonempty boundary sets, an electrical potential equal
to zero on `A0` and one on `A1` realizes the effective conductance as the net outward current
on `A1`. -/
theorem effectiveConductance_eq_netFlowOnSet
    (_hA0 : A0.Nonempty) (_hA1 : A1.Nonempty) (_hdisj : Disjoint A0 A1)
    (hu : IsElectricalPotential C (A0 ∪ A1) u)
    (hu0 : Set.EqOn u (fun _ : E ↦ 0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ 1) A1) :
    effectiveConductance C A0 A1 =
      netFlowOnSet (electricalCurrent C u) A1 := by
  -- Rewrite the target current as the energy of the chosen electrical potential.
  have hflow_eq_energy :
      netFlowOnSet (electricalCurrent C u) A1 = energy C u :=
    netFlowOnSet_electricalCurrent_eq_energy hu hu0 hu1
  have hchosen :
      energy C u ∈
        energy C ''
          {v : E → ℝ | Set.EqOn v (fun _ : E ↦ 0) A0 ∧ Set.EqOn v (fun _ : E ↦ 1) A1} := by
    exact ⟨u, ⟨hu0, hu1⟩, rfl⟩
  let S : Set ℝ :=
    energy C ''
      {v : E → ℝ | Set.EqOn v (fun _ : E ↦ 0) A0 ∧ Set.EqOn v (fun _ : E ↦ 1) A1}
  have hS_bddBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact energy_nonneg C v
  have hS_nonempty : S.Nonempty := ⟨energy C u, by simpa [S] using hchosen⟩
  simp only [effectiveConductance_eq_sInf_energy]
  change sInf S = netFlowOnSet (electricalCurrent C u) A1
  refine le_antisymm ?_ ?_
  · -- The chosen electrical potential is one admissible competitor in the infimum.
    calc
      sInf S
          ≤ energy C u := by
              exact csInf_le hS_bddBelow (by simpa [S] using hchosen)
      _ = netFlowOnSet (electricalCurrent C u) A1 := hflow_eq_energy.symm
  · -- Every other admissible potential has at least the same energy as the electrical one.
    calc
      netFlowOnSet (electricalCurrent C u) A1 = energy C u := hflow_eq_energy
      _ ≤ sInf S := by
            refine le_csInf hS_nonempty ?_
            intro r hr
            rcases hr with ⟨v, ⟨hv0, hv1⟩, rfl⟩
            exact energy_le_of_electricalPotential hu hu0 hu1 hv0 hv1

/-- Rayleigh's monotonicity principle on a finite vertex set with disjoint nonempty boundaries.
For symmetric conductance families `C` and `C'` with finite outgoing conductance sums at each
vertex, pointwise `C' ≤ C` implies that the effective conductance for `C'` is at most that
for `C`. -/
theorem effectiveConductance_mono
    (_hC_symm : ∀ x y : E, C x y = C y x)
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (_hC'_symm : ∀ x y : E, C' x y = C' y x)
    (hC'_finite : ∀ x : E, conductance C' x < ∞)
    (_hA0 : A0.Nonempty) (_hA1 : A1.Nonempty) (hdisj : Disjoint A0 A1)
    (hCC' : ∀ x y : E, C' x y ≤ C x y) :
    effectiveConductance C' A0 A1 ≤ effectiveConductance C A0 A1 := by
  classical
  -- Compare the energies on the common set of admissible potentials.
  let admissible : Set (E → ℝ) :=
    {v : E → ℝ | Set.EqOn v (fun _ : E ↦ 0) A0 ∧ Set.EqOn v (fun _ : E ↦ 1) A1}
  let S : Set ℝ := energy C '' admissible
  let S' : Set ℝ := energy C' '' admissible
  let boundaryPotential : E → ℝ := fun x ↦ if x ∈ A1 then 1 else 0
  have hdisj_left : ∀ ⦃x : E⦄, x ∈ A0 → x ∈ A1 → False := Set.disjoint_left.mp hdisj
  have hboundary0 : Set.EqOn boundaryPotential (fun _ : E ↦ 0) A0 := by
    -- On `A0`, disjointness rules out the `A1` branch of the witness potential.
    intro x hx
    have hxA1 : x ∉ A1 := fun hx1 ↦ hdisj_left hx hx1
    simp [boundaryPotential, hxA1]
  have hboundary1 : Set.EqOn boundaryPotential (fun _ : E ↦ 1) A1 := by
    -- On `A1`, the witness potential is constantly equal to `1`.
    intro x hx
    simp [boundaryPotential, hx]
  have hS_nonempty : S.Nonempty := by
    refine ⟨energy C boundaryPotential, ?_⟩
    exact ⟨boundaryPotential, ⟨hboundary0, hboundary1⟩, rfl⟩
  have hS'_bddBelow : BddBelow S' := by
    -- Every Dirichlet energy in the `C'`-network is nonnegative.
    refine ⟨0, ?_⟩
    intro r hr
    rcases hr with ⟨v, hv, rfl⟩
    exact energy_nonneg C' v
  simp only [effectiveConductance_eq_sInf_energy]
  change sInf S' ≤ sInf S
  refine le_csInf hS_nonempty ?_
  intro r hr
  rcases hr with ⟨v, ⟨hv0, hv1⟩, rfl⟩
  have hmemS' : energy C' v ∈ S' := ⟨v, ⟨hv0, hv1⟩, rfl⟩
  -- The same admissible potential belongs to both infimum sets, so pointwise energy monotonicity
  -- transfers directly to the infima.
  exact le_trans (csInf_le hS'_bddBelow hmemS')
    (energy_mono_of_conductance_le hC_finite hC'_finite hCC' v)

/-- On two finite networks with symmetric conductances and finite outgoing conductance sums,
pointwise smaller conductances give no greater net outward current on `A1`. Both currents
come from electrical potentials equal to zero on `A0` and one on `A1`, where `A0` and `A1`
are disjoint and nonempty. -/
theorem netFlowOnSet_le_of_conductance_le
    (hC_symm : ∀ x y : E, C x y = C y x)
    (hC_finite : ∀ x : E, conductance C x < ∞)
    (hC'_symm : ∀ x y : E, C' x y = C' y x)
    (hC'_finite : ∀ x : E, conductance C' x < ∞)
    (hA0 : A0.Nonempty) (hA1 : A1.Nonempty) (hdisj : Disjoint A0 A1)
    (hCC' : ∀ x y : E, C' x y ≤ C x y)
    (hu : IsElectricalPotential C (A0 ∪ A1) u)
    (hu0 : Set.EqOn u (fun _ : E ↦ 0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ 1) A1)
    (hu' : IsElectricalPotential C' (A0 ∪ A1) u')
    (hu'0 : Set.EqOn u' (fun _ : E ↦ 0) A0)
    (hu'1 : Set.EqOn u' (fun _ : E ↦ 1) A1) :
    netFlowOnSet (electricalCurrent C' u') A1 ≤
      netFlowOnSet (electricalCurrent C u) A1 := by
  rw [← effectiveConductance_eq_netFlowOnSet hA0 hA1 hdisj hu' hu'0 hu'1,
    ← effectiveConductance_eq_netFlowOnSet hA0 hA1 hdisj hu hu0 hu1]
  exact effectiveConductance_mono
    hC_symm hC_finite hC'_symm hC'_finite hA0 hA1 hdisj hCC'

end ProbabilityTheory.Dirichlet
