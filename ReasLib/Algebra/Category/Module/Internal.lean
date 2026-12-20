/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Ring.Internal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Internal modules over internal ring objects

This module defines left modules over ring objects in a braided cartesian monoidal category,
their morphisms and bundled category, and their functorial image under braided monoidal functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.AddMonObj CategoryTheory.MonObj

noncomputable section

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A left module object over an internal ring `R` consists of a commutative additive-group
object, a left action of the multiplicative monoid of `R`, and the two distributivity laws. -/
class ModuleObj (R : RingObjCat C) (M : C)
    extends AddGrpObj M, IsCommAddMonObj M, ModObj R.X M where
  /-- Addition of scalars distributes over the action. -/
  add_smul (M) :
    σ[R.X] ▷ M ≫ γ[R.X, M] =
      lift (fst R.X R.X ▷ M ≫ γ[R.X, M])
          (snd R.X R.X ▷ M ≫ γ[R.X, M]) ≫
        σ[M]
  /-- The action of a scalar distributes over addition in the module. -/
  smul_add (M) :
    R.X ◁ σ[M] ≫ γ[R.X, M] =
      lift ((R.X ◁ fst M M) ≫ γ[R.X, M])
          ((R.X ◁ snd M M) ≫ γ[R.X, M]) ≫
        σ[M]

/-- A morphism of internal `R`-modules is both additive and compatible with the left action. -/
class IsModuleHom (R : RingObjCat C) {M N : C}
    [ModuleObj R M] [ModuleObj R N] (f : M ⟶ N) : Prop
    extends IsAddMonHom f, IsModHom R.X f

namespace IsModuleHom

end IsModuleHom

/-- The bundled category of left module objects over an internal ring `R`. -/
abbrev ModuleObjCat (R : RingObjCat C) := Σ X : C, ModuleObj R X

namespace ModuleObjCat

/-- Construct a bundled internal module from its carrier and module structure. -/
def mk {R : RingObjCat C} (X : C) (moduleObj : ModuleObj R X) : ModuleObjCat R :=
  ⟨X, moduleObj⟩

/-- The carrier of a bundled internal module. -/
abbrev X {R : RingObjCat C} (M : ModuleObjCat R) : C := M.1

/-- The internal module structure carried by a bundled internal module. -/
abbrev moduleObj {R : RingObjCat C} (M : ModuleObjCat R) : ModuleObj R M.X := M.2

/-- A bundled morphism of internal left modules. -/
abbrev Hom {R : RingObjCat C} (M N : ModuleObjCat R) :=
  {f : M.X ⟶ N.X //
    @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj f}

namespace Hom

/-- Construct a bundled internal-module morphism from its map and preservation proof. -/
def mk {R : RingObjCat C} {M N : ModuleObjCat R} (hom : M.X ⟶ N.X)
    (isModuleHom : @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj hom) : Hom M N :=
  ⟨hom, isModuleHom⟩

/-- The underlying morphism of a bundled internal-module morphism. -/
abbrev hom {R : RingObjCat C} {M N : ModuleObjCat R} (f : Hom M N) : M.X ⟶ N.X := f.1

/-- The proof that a bundled internal-module morphism preserves module structure. -/
abbrev isModuleHom {R : RingObjCat C} {M N : ModuleObjCat R} (f : Hom M N) :
    @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj f.1 := f.2

end Hom

end ModuleObjCat

namespace Functor

variable {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Braided]
variable {R : RingObjCat C}

/-- The additive-group structure on the image of an internal module. -/
noncomputable abbrev mapModuleAddGrpObj (M : ModuleObjCat R) :
    AddGrpObj (F.obj M.X) :=
  (F.mapAddGrp.obj { X := M.X, addGrp := M.moduleObj.toAddGrpObj }).addGrp

/-- Addition on the image of an internal module. -/
noncomputable abbrev mapModuleAdd (M : ModuleObjCat R) :
    F.obj M.X ⊗ F.obj M.X ⟶ F.obj M.X :=
  @AddMonObj.add D _ _ _ (mapModuleAddGrpObj F M).toAddMonObj

/-- The scalar action on the image of an internal module. -/
noncomputable def mapModuleSmul (M : ModuleObjCat R) :
    F.obj R.X ⊗ F.obj M.X ⟶ F.obj M.X :=
  LaxMonoidal.μ F R.X M.X ≫ F.map M.moduleObj.toModObj.smul

end Functor

end CategoryTheory
