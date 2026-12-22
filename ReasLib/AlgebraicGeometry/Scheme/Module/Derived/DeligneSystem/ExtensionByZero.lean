/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem
public import ReasLib.CategoryTheory.Pro.HomColimit
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Morphisms from a Deligne pro-object

For a positive sequential system of bounded coherent complexes,
`proHomColimitEquiv` identifies maps from its pro-object to a constant
bounded coherent complex with the filtered colimit of maps from the
individual stages. This gives the Hom calculation for pro-objects
used to model extension by zero along an open immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {X U : Scheme.{v}} (j : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

/-- The canonical Hom-colimit equivalence for a presented bounded coherent pro-object. -/
noncomputable def proHomColimitEquiv
    (A : PNatInverseSystem Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf])
    (L : Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]) :
    ((@Pro.lim Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf] _
      (OrderDual ℕ+) _ _ _ _).obj A ⟶ Pro.yoneda.obj L) ≃
        (Pro.homColimit A).obj L :=
  (FullyFaithful.homEquiv Pro.inclusion.fullyFaithful).trans <|
    (opEquiv _ _).trans <|
      (Iso.homCongr (Coyoneda.opIso.app (op L)) (Pro.limInclusionIso A)).trans
        coyonedaEquiv

end DeligneSystem

end ModuleDerived

end Scheme

end AlgebraicGeometry
