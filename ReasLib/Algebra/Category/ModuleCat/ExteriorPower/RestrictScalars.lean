/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.DegreeOne
public import ReasLib.LinearAlgebra.ExteriorPower.RestrictScalars

/-!
# Exterior powers and restriction of scalars

This file bundles the map on exterior powers induced by a morphism whose target is a module over
a different commutative ring.  The scalar restriction remains visible in the target object, so
the construction composes with `ModuleCat.restrictScalars` without changing ambient instances.

@stack 0H1C
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace ModuleCat.exteriorPower

variable {R S T : Type u}
variable [CommRing R] [CommRing S] [CommRing T]

/-- The map on degree-`n` exterior powers induced by a morphism into a restriction of scalars. -/
@[stacks 0H1C "exterior power of a scalar-restriction morphism"]
noncomputable def mapRestrictScalars (φ : R →+* S)
    {M : ModuleCat.{v} R} {N : ModuleCat.{v} S}
    (f : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ) :
    M.exteriorPower n ⟶ (ModuleCat.restrictScalars φ).obj (N.exteriorPower n) := by
  -- Local instance justification (noncanonical choice): φ specifies the scalar action and can differ from an ambient algebra map.
  letI : Algebra R S := φ.toAlgebra
  exact ConcreteCategory.ofHom
    (C := ModuleCat R)
    (_root_.exteriorPower.RestrictScalars.map (R := R) (S := S) n
      (show M →ₗ[R] _root_.RestrictScalars R S N from f.hom))

end ModuleCat.exteriorPower
