module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Optimization.NetworkFlow.Ohmic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Conductance and resistance of parallel wires

A finite family of wires in parallel is represented by a two-vertex network whose
off-diagonal conductance is the sum of the wire conductances. With endpoint
voltages zero and one, the effective conductance for finite positive wire
conductances is their sum. For positive wire resistances, the effective resistance
is the reciprocal of the sum of their reciprocals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

variable {n : ℕ}

/-- The two-vertex conductance network obtained by putting the wire conductances `C i` in
parallel between the boundary vertices `0` and `1`. -/
@[expose]
def parallelConductance (C : Fin n → ℝ≥0∞) : Fin 2 → Fin 2 → ℝ≥0∞ :=
  fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then
      ∑ t, C t
    else
      0

-- On the two-vertex network, the boundary values `u 0 = 0` and `u 1 = 1` directly
-- determine the induced current. For finite positive wire conductances, the total flow through
-- `1` is exactly the sum of those conductances, with no loss from `toReal` at `∞`.
/-- For parallel wires with finite positive conductances and endpoint voltages zero
and one, the net flow at vertex one is the sum of the wire conductances
converted to a real number. -/
theorem parallelEffectiveConductance_eq_sum
    {u : Fin 2 → ℝ} {C : Fin n → ℝ≥0∞}
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hfinite : ∀ i : Fin n, C i < ∞)
    (_hpos : ∀ i : Fin n, 0 < C i) :
    netFlowOnSet (electricalCurrent (parallelConductance C) u) ({1} : Set (Fin 2)) =
      (∑ i, C i).toReal := by
  -- On the two-vertex parallel network, the only nonzero boundary current is the
  -- current from `1` to `0`, and its conductance is the total parallel conductance.
  have hsum_toReal : (∑ i, C i).toReal = ∑ i, (C i).toReal := by
    rw [ENNReal.toReal_sum]
    intro i hi
    exact ne_of_lt (hfinite i)
  simp [netFlowOnSet_def, netFlowAt_def, Fin.sum_univ_two, electricalCurrent_apply,
    parallelConductance, hsum_toReal, h0, h1]

-- Apply the conductance formula to the conductance family `i ↦ (R i)⁻¹`; positive
-- resistances give finite positive conductances. Taking the reciprocal of the boundary current
-- gives the effective resistance.
/-- For parallel wires with positive resistances and endpoint voltages zero and
one, the reciprocal of the net flow at vertex one equals the reciprocal of
the sum of the wire conductances. -/
theorem parallelEffectiveResistance_eq_reciprocalSum
    {u : Fin 2 → ℝ} {R : Fin n → ℝ}
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hR_pos : ∀ i : Fin n, 0 < R i) :
    (1 /
      netFlowOnSet
        (electricalCurrent (parallelConductance fun i ↦ ENNReal.ofReal ((R i)⁻¹)) u)
        ({1} : Set (Fin 2)) : ℝ) =
      (∑ i, (R i)⁻¹)⁻¹ := by
  -- Specialize the parallel conductance formula to reciprocal resistances and then
  -- take reciprocals on both sides.
  have htoReal_inv : ∀ i : Fin n, (ENNReal.ofReal ((R i)⁻¹)).toReal = (R i)⁻¹ := by
    intro i
    rw [ENNReal.toReal_ofReal]
    exact inv_nonneg.2 (le_of_lt (hR_pos i))
  have hflow :
      netFlowOnSet
          (electricalCurrent (parallelConductance fun i ↦ ENNReal.ofReal ((R i)⁻¹)) u)
          ({1} : Set (Fin 2)) =
        ∑ i, (R i)⁻¹ := by
    have hflowRaw :
        netFlowOnSet
            (electricalCurrent (parallelConductance fun i ↦ ENNReal.ofReal ((R i)⁻¹)) u)
            ({1} : Set (Fin 2)) =
          (∑ i, ENNReal.ofReal ((R i)⁻¹)).toReal := by
      exact parallelEffectiveConductance_eq_sum (u := u)
        (C := fun i ↦ ENNReal.ofReal ((R i)⁻¹)) h0 h1
        (fun i ↦ by simp)
        (fun i ↦ by simpa using ENNReal.ofReal_pos.mpr (inv_pos.2 (hR_pos i)))
    calc
      netFlowOnSet
          (electricalCurrent (parallelConductance fun i ↦ ENNReal.ofReal ((R i)⁻¹)) u)
          ({1} : Set (Fin 2))
          = (∑ i, ENNReal.ofReal ((R i)⁻¹)).toReal := hflowRaw
      _ = ∑ i, (R i)⁻¹ := by
            rw [ENNReal.toReal_sum]
            · refine Finset.sum_congr rfl ?_
              intro i hi
              exact htoReal_inv i
            · intro i hi
              simp
  rw [hflow]
  simp [one_div]

end ProbabilityTheory
