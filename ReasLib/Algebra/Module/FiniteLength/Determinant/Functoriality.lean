/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant

/-!
# Functoriality of finite-length determinant lines

An equivalence of finite-length modules acts on admissible sequences and therefore on their
determinant lines. The quotient construction is kept behind its symbol-level specification.
-/

@[expose] public section

noncomputable section

universe u v

namespace Module.FiniteLengthDeterminant

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M N P : Type v}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

/-- Apply a linear equivalence to an admissible sequence, reindexing by preservation of length. -/
def mapSequence (hM : IsFiniteLength R M) (hN : IsFiniteLength R N)
    (e : M ≃ₗ[R] N) (s : Symbol R M hM) :
    Fin (length R N hN) → N :=
  fun i ↦ e (s.1 ((finCongr (congrArg ENat.toNat e.length_eq)).symm i))

end Module.FiniteLengthDeterminant
