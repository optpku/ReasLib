/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IntegerComparison
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower
public import ReasLib.RingTheory.Sequence.Koszul.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.OffDiagonal

/-! # Exterior powers and off-diagonal sign-semi-invariant sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Ring homomorphism `integerModule ⟶ 𝒪(V)` from the sheafification unit of the
constant integer ring sheaf. -/
noncomputable def integerModuleToConstRing (X : AlgebraicSpace S)
    (V : (smallEtaleSite X)ᵒᵖ) :
    integerModule →+* (constantIntegerRingSheaf X).obj.obj V :=
  (((sheafificationAdjunction (smallEtaleTopology X) CommRingCat.{u + 1}).unit.app
        ((Functor.const ((smallEtaleSite X)ᵒᵖ)).obj
          (CommRingCat.of (ULift.{u + 1} ℤ)))).app V).hom

/-- `integerModuleToConstRing` is the section of the constant-ring sheafification unit. -/
theorem integerModuleToConstRing_eq (X : AlgebraicSpace S)
    (V : (smallEtaleSite X)ᵒᵖ) :
    integerModuleToConstRing X V =
      (((sheafificationAdjunction (smallEtaleTopology X) CommRingCat.{u + 1}).unit.app
            ((Functor.const ((smallEtaleSite X)ᵒᵖ)).obj
              (CommRingCat.of (ULift.{u + 1} ℤ)))).app V).hom :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
