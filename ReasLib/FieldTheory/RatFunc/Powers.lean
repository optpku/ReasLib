/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/RatFunc/AsPolynomial.lean
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import ReasLib.Tactic.StacksAttribute

/-! # Numerators and denominators of powers of the variable
-/

@[expose] public section

add_to_stacks 09G1 "transcendental case" RatFunc.algEquivOfTranscendental

namespace RatFunc

@[simp] theorem num_X_pow (F : Type*) [Field F] (n : ℕ) : (X ^ n).num (K := F) = .X ^ n := by
  rw [X, ← map_pow, num_algebraMap]

@[simp] theorem denom_X_pow (F : Type*) [Field F] (n : ℕ) : (X ^ n).denom (K := F) = 1 := by
  rw [X, ← map_pow, denom_algebraMap]

end RatFunc
