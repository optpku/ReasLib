/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra.Ring
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.TensorAlgebra.Ring
public import ReasLib.Topology.Sheaves.Stalks.Filtered
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Algebra presheaves and stalks

This file constructs the canonical comparisons from stalks of sectionwise tensor, symmetric,
and exterior algebras to the corresponding algebra of the stalk module.  All constructions are
owned at the module-presheaf layer and are independent of sheafification and ringed spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.AlgebraStalk

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}

/-- The underlying ring of a commutative-ring presheaf stalk is canonically the stalk of its
underlying ring-valued presheaf. -/
noncomputable abbrev baseStalkIso (R : X.Presheaf CommRingCat.{u}) (x : X) :
    (forget₂ CommRingCat RingCat).obj (R.stalk x) ≅
      TopCat.Presheaf.filteredStalk (C := RingCat.{u}) x
        (CategoryTheory.Presheaf.ringPresheafOfComm R) :=
  TopCat.Presheaf.stalkCompIsoOf x (forget₂ CommRingCat RingCat) R

/-- The structural ring map from the base stalk to the stalk of a ring-valued algebra
presheaf. -/
noncomputable def structureMap (A : X.Presheaf RingCat.{u})
    (η : CategoryTheory.Presheaf.ringPresheafOfComm R ⟶ A) (x : X) :
    R.stalk x →+* TopCat.Presheaf.filteredStalk (C := RingCat.{u}) x A :=
  ((baseStalkIso R x).hom ≫
    (TopCat.Presheaf.filteredStalkFunctor (C := RingCat.{u}) x).map η).hom

/-- A comparison between a ring-valued presheaf and the additive presheaf underlying a module
presheaf induces the corresponding comparison of stalks. -/
noncomputable def sourceAddIso (A : X.Presheaf RingCat.{u})
    (M : PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm R))
    (e : A ⋙ forget₂ RingCat AddCommGrpCat.{u} ≅ M.presheaf) (x : X) :
    (forget₂ (ModuleCat (R.stalk x)) AddCommGrpCat.{u}).obj
        (PresheafOfModules.stalkModuleCatOfCommRing M x) ≅
      (forget₂ RingCat AddCommGrpCat.{u}).obj
        (TopCat.Presheaf.filteredStalk (C := RingCat.{u}) x A) :=
  (TopCat.Presheaf.filteredStalkFunctor (C := AddCommGrpCat.{u}) x).mapIso e.symm ≪≫
    (TopCat.Presheaf.stalkCompIsoOf x (forget₂ RingCat AddCommGrpCat) A).symm

/-- A comparison between a commutative-ring-valued presheaf and the additive presheaf
underlying a module presheaf induces the corresponding comparison of stalks. -/
noncomputable def sourceAddIsoOfComm (A : X.Presheaf CommRingCat.{u})
    (M : PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm R))
    (e : A ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{u} ≅
      M.presheaf) (x : X) :
    (forget₂ (ModuleCat (R.stalk x)) AddCommGrpCat.{u}).obj
        (PresheafOfModules.stalkModuleCatOfCommRing M x) ≅
      (forget₂ RingCat AddCommGrpCat.{u}).obj
        ((forget₂ CommRingCat RingCat).obj
          (TopCat.Presheaf.filteredStalk (C := CommRingCat.{u}) x A)) :=
  (TopCat.Presheaf.filteredStalkFunctor (C := AddCommGrpCat.{u}) x).mapIso e.symm ≪≫
    (TopCat.Presheaf.stalkCompIsoOf x
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) A).symm

end PresheafOfModules.AlgebraStalk

namespace PresheafOfModules.TensorAlgebra.Stalk

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
variable (F : PresheafOfModules
  (CategoryTheory.Presheaf.ringPresheafOfComm R)) (x : X)

/-- The tensor algebra of the stalk module. -/
abbrev target : ModuleCat (R.stalk x) :=
  (PresheafOfModules.stalkModuleCatOfCommRing F x).tensorAlgebra

/-- The degree-one tensor-algebra generator determined by the germ of a section. -/
def germGenerator (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) : target F x :=
  ModuleCat.tensorAlgebra.ι (PresheafOfModules.stalkModuleCatOfCommRing F x)
    (TopCat.Presheaf.germ F.presheaf U x hx m)

end PresheafOfModules.TensorAlgebra.Stalk

namespace PresheafOfModules.SymmetricAlgebra.Stalk

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
variable (F : PresheafOfModules
  (CategoryTheory.Presheaf.ringPresheafOfComm R)) (x : X)

/-- The symmetric algebra of the stalk module. -/
abbrev target : ModuleCat (R.stalk x) :=
  (PresheafOfModules.stalkModuleCatOfCommRing F x).symmetricAlgebra

/-- The degree-one symmetric-algebra generator determined by the germ of a section. -/
def germGenerator (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) : target F x :=
  ModuleCat.symmetricAlgebra.ι (PresheafOfModules.stalkModuleCatOfCommRing F x)
    (TopCat.Presheaf.germ F.presheaf U x hx m)

end PresheafOfModules.SymmetricAlgebra.Stalk

namespace PresheafOfModules.ExteriorAlgebra.Stalk

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
variable (F : PresheafOfModules
  (CategoryTheory.Presheaf.ringPresheafOfComm R)) (x : X)

/-- The exterior algebra of the stalk module. -/
abbrev target : ModuleCat (R.stalk x) :=
  (PresheafOfModules.stalkModuleCatOfCommRing F x).exteriorAlgebra

/-- The degree-one exterior-algebra generator determined by the germ of a section. -/
def germGenerator (U : Opens X) (hx : x ∈ U) (m : F.obj (op U)) : target F x :=
  ModuleCat.exteriorAlgebra.ι (PresheafOfModules.stalkModuleCatOfCommRing F x)
    (TopCat.Presheaf.germ F.presheaf U x hx m)

end PresheafOfModules.ExteriorAlgebra.Stalk
