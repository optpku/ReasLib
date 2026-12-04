/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeOver.Base
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative

/-!
# Bounded-below coherent complexes for exceptional inverse image

For a scheme `X`, `DerivedCoh.Plus X` denotes the bounded-below derived category of
modules with coherent cohomology. For a scheme of finite type over a Noetherian
base, `coherentOfPlus` views such a complex in the derived category with coherent
cohomology by forgetting its lower bound. The module also supplies the identity
comparison for the induced functor on homotopy categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.Bicategory DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.Functor

/-- The functor on homotopy categories induced by the identity functor is canonically
isomorphic to the identity functor. -/
noncomputable def mapHomotopyCategoryIdIso (A : Type u) [Category A] [Preadditive A] :
    (𝟭 A).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      𝟭 (HomotopyCategory A (ComplexShape.up ℤ)) :=
  Quotient.natIsoLift _
    (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ))
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)))

end CategoryTheory.Functor

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived

end AlgebraicGeometry.RingedSpace.modulePullbackDerived

namespace AlgebraicGeometry.Scheme

namespace DerivedCoh

/-- The bounded-below derived category of modules with coherent cohomology on `X`. -/
abbrev Plus (X : Scheme.{u}) :=
  D⁺[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]

end DerivedCoh

namespace NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {ωS : RingedSpace.ModuleDerived S.toRingedSpace} 

/-- The underlying coherent object of a bounded-below coherent complex. -/
def coherentOfPlus (X : FiniteTypeOver S) (K : DerivedCoh.Plus X.obj.left) :
    D[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf] :=
  ⟨K.obj.obj, K.property⟩

end NewUpperShriekAssignment

end AlgebraicGeometry.Scheme
