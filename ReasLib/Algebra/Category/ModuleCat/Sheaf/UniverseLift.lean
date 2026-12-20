/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Universe lifts of coefficient rings

The functor `ringFunctor` sends a ring to its `ULift` in the next universe.
It sends each ring homomorphism to the map obtained by lowering its input,
applying the original homomorphism, and lifting the output. This gives a
universe change for the coefficient rings used in sheaves of modules.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe u v
namespace SheafOfModules.UniverseLift

/-- Explicit ULift of the supplied ring homomorphism. -/
def ringHom {R S : RingCat.{u}} (f : R ⟶ S) :
    RingCat.of (ULift.{u+1} R) ⟶ RingCat.of (ULift.{u+1} S) :=
  RingCat.ofHom
    { toFun := fun x => ULift.up (f.hom x.down)
      map_zero' := congrArg ULift.up f.hom.map_zero
      map_one' := congrArg ULift.up f.hom.map_one
      map_add' := fun x y => congrArg ULift.up (f.hom.map_add x.down y.down)
      map_mul' := fun x y => congrArg ULift.up (f.hom.map_mul x.down y.down) }

/-- Both ring carriers and ring homomorphisms are the actual ULift data. -/
def ringFunctor : RingCat.{u} ⥤ RingCat.{u + 1} where
  obj R := RingCat.of (ULift.{u+1} R)
  map f := ringHom f
  map_id R := by ext x; rfl
  map_comp f g := by ext x; rfl

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u})

end SheafOfModules.UniverseLift
