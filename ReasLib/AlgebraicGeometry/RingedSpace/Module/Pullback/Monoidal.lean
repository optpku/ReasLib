/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback of module sheaves on ringed spaces

The explicit `CoreMonoidal` boundary specializes the commutative ringed-site pullback owner to a
ringed-space morphism. Inverse image of opens is representably flat, which also supplies the
canonical monoidal pullback structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/- The explicit core is the ringed-space specialization of the ringed-site owner. -/
/-- The presheaf-level core consumed by the ringed-space pullback constructors. -/
@[stacks 01CD "explicit monoidal pullback core"]
abbrev presheafCore (f : X ⟶ Y) :=
  SheafOfModules.Pullback.presheafCore.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier)
    (K := Opens.grothendieckTopology X.carrier)
    (O := Y.sheaf) (O' := X.sheaf)
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)
    (pullbackExists := by
      exact Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top
          (F := Opens.map f.hom.base)
          (R := (CategoryTheory.Sheaf.ringSheafOfComm X.sheaf).obj)
          (SheafOfModules.Pullback.ringMap (Opens.map f.hom.base)
            (commRingSheafPushforwardMap f)).hom))

section Compatibility

end Compatibility

end AlgebraicGeometry.RingedSpace.Hom
