/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard
public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import Mathlib.Algebra.Homology.EulerCharacteristic
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.MinimalFreeModel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison
public import ReasLib.Algebra.Homology.CochainComplex.Determinant.CanonicalElement
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Subcategory
public import ReasLib.RingTheory.PicardGroup.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.OverField.BaseField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import ReasLib.CategoryTheory.RepresentablePresheaf
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Étale pullback for a change of compactification

The abbreviation `ActualCompactificationChange.pullbackFunctor` gives pullback
of sheaves of abelian groups on the small étale sites along a morphism
`f : D ⟶ C`. It is the inverse-image functor induced by base change of étale
schemes along `f`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualCompactificationChange
variable {U C D : Scheme.{u}}
variable (j : U ⟶ C) (j' : U ⟶ D) (f : D ⟶ C)
variable [IsOpenImmersion j] [IsOpenImmersion j']
variable (hcart : IsPullback (𝟙 U) j' j f)

variable [HasSheafify C.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasSheafify D.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (etaleRestriction j').op.HasLeftKanExtension F]
variable [∀ F : C.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}, (smallEtalePullback f).op.HasLeftKanExtension F]

abbrev pullbackFunctor := (smallEtalePullback f).sheafPullback AddCommGrpCat.{u + 1}
  C.smallEtaleTopology D.smallEtaleTopology

variable [HasExt.{u + 1} (Sheaf C.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf D.smallEtaleTopology AddCommGrpCat.{u + 1})]

variable [hproper : IsProper f]

end ActualCompactificationChange
