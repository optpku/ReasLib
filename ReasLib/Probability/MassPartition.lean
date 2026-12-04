/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Decreasing mass partitions

A mass partition is a nonincreasing sequence of nonnegative weights with sum
one. Ranked jump sequences carry nonincreasing jump sizes and a positive total
mass. Dividing their jump sizes by the total gives a mass partition, as used
in the construction of Poisson–Dirichlet laws.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

noncomputable section

namespace ProbabilityTheory

/-- The state space
`S = {(x₁ ≥ x₂ ≥ ⋯ ≥ 0) : x₁ + x₂ + ⋯ = 1}` of decreasing mass partitions appearing in the
Poisson--Dirichlet construction. -/
abbrev MassPartition : Type :=
  {x : ℕ → NNReal // Antitone x ∧ Summable x ∧ ∑' n, x n = 1}

/-- A mass partition evaluates at each rank by its underlying sequence. -/
@[expose] instance MassPartition.instCoeFun : CoeFun MassPartition (fun _ ↦ ℕ → NNReal) where
  coe x := x.1

/-- The mass partition with a single block of mass `1`. -/
@[expose] def singletonMassPartition : MassPartition :=
  ⟨fun n ↦ if n = 0 then 1 else 0, by
    constructor
    · intro i j hij
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · simp [hj]
        · simp [hj]
      · have hj : j ≠ 0 := by
          intro hj
          apply hi
          exact Nat.eq_zero_of_le_zero (hj ▸ hij)
        simp [hi, hj]
    constructor
    · exact (hasSum_ite_eq 0 (1 : NNReal)).summable
    · exact (hasSum_ite_eq 0 (1 : NNReal)).tsum_eq⟩

/-- Decreasing summable jump sizes with positive total mass. -/
structure RankedJumpSequence where
  /-- The jump sizes, listed in decreasing order. -/
  jumpSizes : ℕ → NNReal
  /-- The jump sizes are ordered decreasingly. -/
  antitone_jumpSizes : Antitone jumpSizes
  /-- The jump-size sequence is summable, so its total mass is defined by a convergent sum. -/
  summable_jumpSizes : Summable jumpSizes
  /-- The terminal mass is positive, so normalization is defined. -/
  tsum_pos_jumpSizes : 0 < ∑' n, jumpSizes n

namespace RankedJumpSequence

/-- The terminal mass `M_θ` is the canonical total sum of the jump sizes. -/
@[expose] def terminalMass (M : RankedJumpSequence) : NNReal :=
  ∑' n, M.jumpSizes n

/-- The jump sizes sum to the terminal mass by definition. -/
theorem tsum_jumpSizes
    (M : RankedJumpSequence) :
    ∑' n, M.jumpSizes n = M.terminalMass :=
  rfl

/-- The terminal mass is positive. -/
theorem terminalMass_pos
    (M : RankedJumpSequence) :
    0 < M.terminalMass := by
  simpa [terminalMass] using M.tsum_pos_jumpSizes

-- Proof sketch: dividing by a fixed positive scalar preserves the decreasing order of the jump
-- sizes, so the normalized jump sequence remains antitone.
/-- Normalizing the ordered jump sizes by the terminal mass preserves the decreasing order. -/
theorem normalize_antitone
    (M : RankedJumpSequence) :
    Antitone (fun n ↦ M.jumpSizes n / M.terminalMass) := by
  -- Compare two jump sizes with the same positive denominator; positivity preserves the order.
  intro i j hij
  exact (div_le_div_iff_of_pos_right M.terminalMass_pos).2 (M.antitone_jumpSizes hij)

-- Proof sketch: use `M.tsum_jumpSizes` and factor out the positive constant `M.terminalMass`.
-- After dividing both sides of `∑' n, M.jumpSizes n = M.terminalMass` by `M.terminalMass`, the
-- normalized series sums to `1`.
/-- The normalized jump sizes of a ranked jump sequence have total mass `1`. -/
theorem tsum_normalize
    (M : RankedJumpSequence) :
    ∑' n, M.jumpSizes n / M.terminalMass = 1 := by
  -- Rewrite division as multiplication by the inverse so the constant factor leaves the `tsum`.
  calc
    (∑' n, M.jumpSizes n / M.terminalMass)
        = ∑' n, M.jumpSizes n * M.terminalMass⁻¹ := by
          simp_rw [div_eq_mul_inv]
    _ = (∑' n, M.jumpSizes n) * M.terminalMass⁻¹ := NNReal.tsum_mul_right M.jumpSizes M.terminalMass⁻¹
    _ = 1 := by
          -- The total jump mass is exactly `M.terminalMass`, so the normalization cancels.
          rw [M.tsum_jumpSizes]
          simp [M.terminalMass_pos.ne']

/-- The normalized jump-size sequence of a ranked jump sequence is summable. -/
theorem summable_normalize
    (M : RankedJumpSequence) :
    Summable (fun n ↦ M.jumpSizes n / M.terminalMass) := by
  simpa using M.summable_jumpSizes.div_const M.terminalMass

/-- The normalized decreasing jump-size sequence obtained by dividing by the terminal mass. -/
@[expose] def normalize
    (M : RankedJumpSequence) : MassPartition :=
  ⟨fun n ↦ M.jumpSizes n / M.terminalMass,
    ⟨normalize_antitone M, summable_normalize M,
      tsum_normalize M⟩⟩

-- Proof sketch: unfold `normalize`; its underlying function is defined
-- coordinatewise by dividing each jump size by the terminal mass.
/-- The underlying sequence of the normalized jump object is `n ↦ m_n / M_θ`. -/
theorem normalize_val
    (M : RankedJumpSequence) :
    (M.normalize : ℕ → NNReal) =
      fun n ↦ M.jumpSizes n / M.terminalMass :=
  rfl

end RankedJumpSequence

end ProbabilityTheory
