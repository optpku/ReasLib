/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.SymmetricAlgebra

/-!
# Symmetric algebras and restriction of scalars

This file constructs the symmetric-algebra map induced by a morphism into a restriction of
scalars.  The varying scalar action is confined to this constructor; consumers receive an
ordinary bundled morphism in `ModuleCat`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.symmetricAlgebra

variable {R S T : Type u}
variable [CommRing R] [CommRing S] [CommRing T]

/-- The multiplicative symmetric-algebra map along a scalar restriction.

The target acquires its `R`-algebra structure by composing its canonical `S`-algebra structure
with `φ`; this action depends on the chosen ring morphism and is therefore kept out of global
instance search. -/
noncomputable def mapRestrictScalarsRingHom (φ : R →+* S)
    {M : ModuleCat R} {N : ModuleCat S}
    (f : M ⟶ (ModuleCat.restrictScalars φ).obj N) :
    SymmetricAlgebra R M →+* SymmetricAlgebra S N :=
  -- Local instance justification (instance diamond): the target `R`-algebra action depends on
  -- the explicit scalar map `φ`, so registering it globally would create competing actions.
  letI : Algebra R (SymmetricAlgebra S N) := Algebra.compHom _ φ
  (SymmetricAlgebra.lift
    (f ≫ (ModuleCat.restrictScalars φ).map (ModuleCat.ofHom (ι N))).hom).toRingHom

end ModuleCat.symmetricAlgebra
