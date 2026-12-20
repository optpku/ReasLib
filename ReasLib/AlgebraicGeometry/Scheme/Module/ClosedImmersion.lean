/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent

/-!
# Coherent modules along closed immersions

This leaf restricts the module-pushforward equivalence for a closed immersion to coherent
modules on locally Noetherian schemes. The underlying annihilation predicate and equivalence
for all module sheaves remain owned by the more general ringed-space API.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ClosedImmersion

variable {X Z : Scheme.{u}}

/-- The property of a coherent module on `X` that is annihilated by the kernel of the
structure-sheaf map associated to `i : Z ⟶ X`. -/
abbrev coherentAnnihilated (i : Z ⟶ X) :
    ObjectProperty (RingedSpace.Coh X.toRingedSpace) :=
  fun M ↦ SheafOfModules.IsAnnihilatedByKernel
    (RingedSpace.Hom.toRingCatSheafHom i.toShHom) M.obj

/-- The category of coherent modules annihilated by the kernel ideal of `i : Z ⟶ X`. -/
abbrev CoherentAnnihilatedModules (i : Z ⟶ X) :=
  (coherentAnnihilated i).FullSubcategory

end AlgebraicGeometry.Scheme.Modules.ClosedImmersion
