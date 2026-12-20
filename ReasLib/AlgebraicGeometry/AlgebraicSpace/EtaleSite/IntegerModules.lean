/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ExtensionByZero

/-!
# Integer-module realizations of abelian sheaves on small étale sites

Abelian sheaves acquire their canonical constant-integer scalar action by
module sheafification. The étale trace is transported to a morphism of these
integer-module sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The constant sheaf of rings `ℤ̲` on the small étale site of an algebraic space. -/
noncomputable abbrev constantIntegerRingSheaf (X : AlgebraicSpace S) :
    Sheaf (smallEtaleTopology X) CommRingCat.{u + 1} :=
  (constantSheaf (smallEtaleTopology X) CommRingCat.{u + 1}).obj
    (CommRingCat.of (ULift.{u + 1} ℤ))

/-- Universe-lifted integers act on an abelian group through the canonical ring
equivalence `ULift ℤ ≃+* ℤ`. -/
noncomputable instance instModuleULiftIntOfAddCommGrpCat
    (A : AddCommGrpCat.{u + 1}) : Module (ULift.{u + 1} ℤ) A :=
  Module.compHom A (ULift.ringEquiv (R := ℤ)).toRingHom

/-- The constant integer ring presheaf acts on any abelian presheaf on a small
étale site. -/
noncomputable instance instModuleConstIntegerRingPresheaf {X : AlgebraicSpace S}
    (F : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) (Y : (smallEtaleSite X)ᵒᵖ) :
    Module
      (((Functor.const (smallEtaleSite X)ᵒᵖ).obj
          (RingCat.of (ULift.{u + 1} ℤ))).obj Y)
      (F.obj Y) :=
  Module.compHom (F.obj Y) (ULift.ringEquiv (R := ℤ)).toRingHom

end AlgebraicGeometry.AlgebraicSpace
