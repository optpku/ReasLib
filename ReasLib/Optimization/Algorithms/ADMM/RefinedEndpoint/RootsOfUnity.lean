/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.FourierRealization
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Roots of unity for the period-1024 Fourier phases

The circle character on the cyclic phase group gives a common sequence of
complex roots. The sequence starts at one and advances by multiplication by
the root with argument π/512, whose real and imaginary parts are the
corresponding cosine and sine. The phase at a given mode and time is the
root indexed by their product modulo 1024.
-/

@[expose] public section

namespace ConsensusADMM.RefinedEndpoint.Period1024

/-- A common root of unity, independent of the Fourier mode index. -/
noncomputable def root (k : ℕ) : ℂ :=
  AddCircle.toCircle (ZMod.toAddCircle (k : Phase))

/-- The zeroth table entry is one. -/
@[simp] theorem root_zero : root 0 = 1 := by simp [root]

/-- Each successive entry is the product of the first root and the preceding entry. -/
theorem root_succ (k : ℕ) : root (k + 1) = root 1 * root k := by
  simp only [root, Nat.cast_add, Nat.cast_one, map_add,
    AddCircle.toCircle_add, Circle.coe_mul]
  exact mul_comm _ _

/-- The real coordinate of the first root is the cosine of π / 512. -/
theorem root_one_re : (root 1).re = Real.cos (Real.pi / 512) := by
  have h := ZMod.toCircle_natCast (N := ADMM.RefinedEndpoint.Data.period) 1
  change root 1 = _ at h
  rw [h, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  norm_num [ADMM.RefinedEndpoint.Data.period]
  ring

/-- The imaginary coordinate of the first root is the sine of π / 512. -/
theorem root_one_im : (root 1).im = Real.sin (Real.pi / 512) := by
  have h := ZMod.toCircle_natCast (N := ADMM.RefinedEndpoint.Data.period) 1
  change root 1 = _ at h
  rw [h, ← Complex.exp_ofReal_mul_I_im]
  congr 2
  push_cast
  norm_num [ADMM.RefinedEndpoint.Data.period]
  ring

/-- The actual mode phases are entries of the common root table. -/
theorem phase_eq_root (h : Coordinate) (k : ℕ) :
    phase h (k : Phase) = root ((mode h * k) % 1024) := by
  have hcast : ((mode h * k % 1024 : ℕ) : Phase) =
      ((mode h * k : ℕ) : Phase) := by
    exact ZMod.natCast_mod (mode h * k) 1024
  change (AddCircle.toCircle (ZMod.toAddCircle
    ((mode h : Phase) * (k : Phase))) : ℂ) = _
  rw [← Nat.cast_mul, ← hcast]
  rfl

end ConsensusADMM.RefinedEndpoint.Period1024
