/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Differential compatibility for equation Gysin morphisms

This file defines coefficient-restricted equation Gysin objects, their induced relative
de Rham differentials, and the compatibility law between them.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DeRham
namespace Gysin

variable {X S : Scheme.{u}}

/-- The coefficient ring sheaf `q⁻¹𝒪_S` restricted to the common zero locus of `fs`. -/
abbrev closedCoefficients (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) :=
  (TopCat.Sheaf.pullback RingCat.{u}
    (SheafOfModules.ClosedSubset.inclusion (ModuleCech.ofSectionsZeroLocus fs))).obj
      (TopCat.Sheaf.ringSheafOfComm.{u, u}
        (RingedSpace.pullbackCoefficients q.toLRSHom.toShHom))

/-- The restricted coefficient-ring map from `q⁻¹𝒪_S` to `𝒪_X` on the common zero locus. -/
abbrev closedStructureMap (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) :
    closedCoefficients q fs ⟶
      SheafOfModules.ClosedSubset.ringSheaf X.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus fs) :=
  (TopCat.Sheaf.pullback RingCat.{u}
    (SheafOfModules.ClosedSubset.inclusion (ModuleCech.ofSectionsZeroLocus fs))).map
      (TopCat.Sheaf.ringSheafOfCommMap.{u, u}
        (RingedSpace.Hom.inverseImageStructureSheafHomComm q.toLRSHom.toShHom))

/-- Restriction of `𝒪_Z`-modules to modules over the coefficient sheaf from `S`. -/
abbrev coefficientRestriction (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) :=
  SheafOfModules.restrictScalars (closedStructureMap q fs)

end Gysin
end DeRham
end Scheme
end AlgebraicGeometry

end
