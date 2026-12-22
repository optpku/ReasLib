/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
public import Mathlib.Order.WithBotTop
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction

/-!
# Open immersions and Deligne systems on compactifications

If a structure morphism is an open immersion, the composite of the interior
immersion of its compactification with the proper structure morphism is
again an open immersion. The compactification triangle identifies that
composite with the original morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

section ProperPushforwardAlong

variable {X Y U : Scheme.{v}} (f : X ⟶ Y) (j' : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian Y] [IsNoetherian U]
variable [IsProper f] [IsOpenImmersion j']

end ProperPushforwardAlong

variable {X U : Scheme.{v}}

/-- The compactification triangle identifies the original open immersion with the composite of
the interior immersion and the proper structure morphism. -/
theorem isOpenImmersion_compactification_comp
    {S : Scheme.{v}} {X : Over S} (hX : IsOpenImmersion X.hom) (P : Compactification.Of S X) :
    IsOpenImmersion (Compactification.Of.ι P ≫ P.obj.right.hom) :=
  (Over.w P.obj.hom).symm ▸ hX

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
