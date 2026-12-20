/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Finite-length determinants and top exterior powers

This file constructs the comparison from the determinant-symbol quotient of a module
annihilated by the maximal ideal to its top exterior power over the residue field.
-/

@[expose] public section

noncomputable section

universe u v

namespace Module.FiniteLengthDeterminant

variable (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
variable [AddCommGroup M] [Module R M]

/-- The free-symbol map sending a family to its wedge in the top exterior power. -/
def wedgeLinearMap (hM : IsFiniteLength R M)
    (hAnn : Module.IsTorsionBySet R M (IsLocalRing.maximalIdeal R))
    (hl :
      -- Local instance justification (search instability): `hAnn` determines this action but cannot be inferred.
      letI : Module (IsLocalRing.ResidueField R) M := hAnn.module
      length R M hM = Module.finrank (IsLocalRing.ResidueField R) M) :
    -- Local instance justification (search instability): `hAnn` determines this action but cannot be inferred.
    letI : Module (IsLocalRing.ResidueField R) M := hAnn.module
    Free R M hM →ₗ[IsLocalRing.ResidueField R]
      ⋀[IsLocalRing.ResidueField R]^(Module.finrank (IsLocalRing.ResidueField R) M) M :=
  -- Local instance justification (search instability): `hAnn` determines this action but cannot be inferred.
  letI : Module (IsLocalRing.ResidueField R) M := hAnn.module
  Finsupp.linearCombination (IsLocalRing.ResidueField R) fun e : Symbol R M hM ↦
    exteriorPower.ιMulti (IsLocalRing.ResidueField R)
      (Module.finrank (IsLocalRing.ResidueField R) M) (e.1 ∘ Fin.cast hl.symm)

end Module.FiniteLengthDeterminant
