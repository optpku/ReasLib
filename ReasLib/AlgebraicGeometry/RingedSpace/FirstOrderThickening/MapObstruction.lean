/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Single
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.FittingMap
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat

/-!
# Obstructions to compatible maps of first-order thickenings

The inverse images of the coefficient sheaves on the back space give a common-space
polynomial presentation. The difference of its two kernel maps defines a canonical derived
obstruction. Its vanishing detects compatible fillings, whose differences are classified by
relative differentials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite SheafOfModules.RingedSite.NaiveCotangent
open SheafOfModules.RingedSite.InverseImage
open Opposite TopologicalSpace
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback RelativeDerivation
open scoped CategoryTheory.Sheaf.FreeAlgebra

set_option maxRecDepth 2048

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening

variable {X2 X'2 S2 S'2 X1 X'1 S1 S'1 : RingedSpace.{u}}
variable {i2 : X2 ⟶ X'2} {f2 : X2 ⟶ S2} {f'2 : X'2 ⟶ S'2} {t2 : S2 ⟶ S'2}
variable {i1 : X1 ⟶ X'1} {f1 : X1 ⟶ S1} {f'1 : X'1 ⟶ S'1} {t1 : S1 ⟶ S'1}
variable {g : X2 ⟶ X1} {s : S2 ⟶ S1} {s' : S'2 ⟶ S'1}
variable [IsFirstOrderThickening i2] [IsFirstOrderThickening t2]
variable [IsFirstOrderThickening i1] [IsFirstOrderThickening t1]

namespace MapObstructionConstruction

private abbrev inverse (g : X2 ⟶ X1) := TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base
private abbrev coefficient (g : X2 ⟶ X1) := (inverse g).obj X1.sheaf
private abbrev base (g : X2 ⟶ X1) (f1 : X1 ⟶ S1) :=
  (inverse g).obj ((TopCat.Sheaf.pullback CommRingCat.{u} f1.hom.base).obj S1.sheaf)
private abbrev reducedMap (g : X2 ⟶ X1) (f1 : X1 ⟶ S1) : base g f1 ⟶ coefficient g :=
  (inverse g).map (inverseImageStructureSheafHomComm f1)
private abbrev targetMap (g : X2 ⟶ X1) : coefficient g ⟶ X2.sheaf :=
  inverseImageStructureSheafHomComm g
private abbrev front (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) :=
  (inverse g).obj ((TopCat.Sheaf.pullback CommRingCat.{u} i1.hom.base).obj X'1.sheaf)
private abbrev frontMap (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) : front g i1 ⟶ coefficient g :=
  (inverse g).map (inverseImageStructureSheafHomComm i1)
private abbrev back (i2 : X2 ⟶ X'2) :=
  (TopCat.Sheaf.pullback CommRingCat.{u} i2.hom.base).obj X'2.sheaf
private abbrev frontToBackQuotient (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) :=
  frontMap g i1 ≫ targetMap g
private abbrev generatorRingSheaf (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :=
  pullback (frontToBackQuotient g i1) (inverseImageStructureSheafHomComm i2)
private abbrev generatorSheaf (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :=
  (sheafForget (Opens.grothendieckTopology X2)).obj (generatorRingSheaf g i1 i2)
private abbrev generatorFront (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :
    generatorRingSheaf g i1 i2 ⟶ front g i1 := pullback.fst _ _
private abbrev generatorBack (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :
    generatorRingSheaf g i1 i2 ⟶ back i2 := pullback.snd _ _
private abbrev generatorAssign (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :=
  (sheafForget (Opens.grothendieckTopology X2)).map (generatorFront g i1 i2 ≫ frontMap g i1)

private abbrev thickBase (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (f'1 : X'1 ⟶ S'1) :=
  (inverse g).obj
    ((TopCat.Sheaf.pullback CommRingCat.{u} (i1 ≫ f'1).hom.base).obj S'1.sheaf)

private def thickBaseToFront (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (f'1 : X'1 ⟶ S'1) :
    thickBase g i1 f'1 ⟶ front g i1 :=
  (inverse g).map ((StructureSheaf.compIso i1 f'1).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} i1.hom.base).map
      (inverseImageStructureSheafHomComm f'1))

private def thickBaseToBack (D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s') :
    thickBase g i1 f'1 ⟶ back i2 :=
  (StructureSheaf.compIso g (i1 ≫ f'1)).hom ≫
    (eqToIso (congrArg
      (fun h : X2 ⟶ S'1 ↦ (TopCat.Sheaf.pullback CommRingCat.{u} h.hom.base).obj S'1.sheaf)
      (RelativeDiagram.g_comp_i1_f'1_eq D))).hom ≫
    (StructureSheaf.compIso i2 (f'2 ≫ s')).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} i2.hom.base).map
      (inverseImageStructureSheafHomComm (f'2 ≫ s'))

private def thickBaseToBase (D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s') :
    thickBase g i1 f'1 ⟶ base g f1 :=
  (inverse g).map ((eqToIso (congrArg
    (fun h : X1 ⟶ S'1 ↦ (TopCat.Sheaf.pullback CommRingCat.{u} h.hom.base).obj S'1.sheaf)
      D.comm.front.w)).hom ≫ (StructureSheaf.compIso f1 t1).inv ≫
        (TopCat.Sheaf.pullback CommRingCat.{u} f1.hom.base).map
          (inverseImageStructureSheafHomComm t1))

private abbrev thickMap (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1) (f'1 : X'1 ⟶ S'1) :=
  thickBaseToFront g i1 f'1 ≫ frontMap g i1

private abbrev thickPolynomialBase (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1)
    (f'1 : X'1 ⟶ S'1) (i2 : X2 ⟶ X'2) :=
  FreeAlgebra.base (thickBase g i1 f'1) (generatorSheaf g i1 i2)
private abbrev polynomialBase (g : X2 ⟶ X1) (f1 : X1 ⟶ S1)
    (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :=
  FreeAlgebra.base (base g f1) (generatorSheaf g i1 i2)
private abbrev thickEvaluation (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1)
    (f'1 : X'1 ⟶ S'1) (i2 : X2 ⟶ X'2) :=
  (FreeAlgebra.evaluation (Under.mk (thickMap g i1 f'1))
    (generatorSheaf g i1 i2) (generatorAssign g i1 i2)).right
private abbrev evaluation (g : X2 ⟶ X1) (f1 : X1 ⟶ S1)
    (i1 : X1 ⟶ X'1) (i2 : X2 ⟶ X'2) :=
  (FreeAlgebra.evaluation (Under.mk (reducedMap g f1))
    (generatorSheaf g i1 i2) (generatorAssign g i1 i2)).right

private def thickToBasePolynomial (D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s') :
    (thickBase g i1 f'1)[generatorSheaf g i1 i2] ⟶ (base g f1)[generatorSheaf g i1 i2] :=
  (FreeAlgebra.evaluation
    (Under.mk (thickBaseToBase D ≫ polynomialBase g f1 i1 i2))
    (generatorSheaf g i1 i2) (FreeAlgebra.generator (base g f1) (generatorSheaf g i1 i2))).right

private def evalFront (g : X2 ⟶ X1) (i1 : X1 ⟶ X'1)
    (f'1 : X'1 ⟶ S'1) (i2 : X2 ⟶ X'2) :
    (thickBase g i1 f'1)[generatorSheaf g i1 i2] ⟶ front g i1 :=
  (FreeAlgebra.evaluation (Under.mk (thickBaseToFront g i1 f'1)) (generatorSheaf g i1 i2)
    ((sheafForget _).map (generatorFront g i1 i2))).right
private def evalBack (D : RelativeDiagram i2 f2 f'2 t2 i1 f1 f'1 t1 g s s') :
    (thickBase g i1 f'1)[generatorSheaf g i1 i2] ⟶ back i2 :=
  (FreeAlgebra.evaluation (Under.mk (thickBaseToBack D)) (generatorSheaf g i1 i2)
    ((sheafForget _).map (generatorBack g i1 i2))).right

private abbrev restrictedIdeal (g : X2 ⟶ X1) (i2 : X2 ⟶ X'2) :=
  (restrictionAlong (targetMap g)).obj (idealModule i2)

end MapObstructionConstruction

namespace MapObstructionConstruction

end MapObstructionConstruction

/-- The adjunction identification `Hom(Ω[f₁], g_* 𝒢₂) ≃ Hom(g^* Ω[f₁], 𝒢₂)`. -/
def homOmegaPushforwardEquiv :
    (Ω[f1] ⟶ (g _*).obj (idealModule i2)) ≃ ((g^*).obj Ω[f1] ⟶ idealModule i2) :=
  ((pullbackPushforwardAdjunction g).homEquiv Ω[f1] (idealModule i2)).symm

/-- `homOmegaPushforwardEquiv` is the inverse of the pullback-pushforward hom-equivalence. -/
theorem homOmegaPushforwardEquiv_apply (α : Ω[f1] ⟶ (g _*).obj (idealModule i2)) :
    homOmegaPushforwardEquiv α =
      ((pullbackPushforwardAdjunction g).homEquiv Ω[f1] (idealModule i2)).symm α := rfl

/-- Degree-zero single of a map `Ω[f₁] ⟶ g_* 𝒢₂`, as a map of complexes. -/
def homOmegaSingle (α : Ω[f1] ⟶ (g _*).obj (idealModule i2)) :
    (CochainComplex.singleFunctor X1.Modules 0).obj Ω[f1] ⟶
      (CochainComplex.singleFunctor X1.Modules 0).obj ((g _*).obj (idealModule i2)) :=
  (CochainComplex.singleFunctor X1.Modules 0).map α

end AlgebraicGeometry.RingedSpace.Thickening
