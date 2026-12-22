/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.MinimalFreeModel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps
public import ReasLib.AlgebraicGeometry.ChowGroup.Envelope
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction.CapTransport
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Closed supports for tensor products

Given two morphisms into a scheme, `tensorZeroLocus` takes the closed subscheme
defined by the product of their kernel ideal sheaves, and `tensorZeroLocusι`
is its canonical closed immersion. The underlying closed set is the union
of the two kernel vanishing loci.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/-- The closed union of two subschemes, defined by the product of their kernel ideals. -/
@[reducible]
def tensorZeroLocus {X X₁ X₁' : Scheme.{u}}
    (i₁ : X₁ ⟶ X) (i₁' : X₁' ⟶ X) : Scheme.{u} :=
  (i₁.ker * i₁'.ker).subscheme

/-- The canonical closed immersion of the union defined by the product of kernel ideals. -/
@[reducible]
def tensorZeroLocusι {X X₁ X₁' : Scheme.{u}}
    (i₁ : X₁ ⟶ X) (i₁' : X₁' ⟶ X) : tensorZeroLocus i₁ i₁' ⟶ X :=
  (i₁.ker * i₁'.ker).subschemeι

open RingedSpace.ModuleDerived

section

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable {δ : S → ℤ} [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom]
variable {X₁ X₂ X₁' X₂' W : Scheme.{u}}
variable (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
variable (i₁' : X₁' ⟶ X.left) (i₂' : X₂' ⟶ X.left)
variable (iW : W ⟶ X.left)
variable [IsClosedImmersion i₁] [IsClosedImmersion i₂]
variable [IsClosedImmersion i₁'] [IsClosedImmersion i₂']
variable [IsClosedImmersion iW]
variable (cover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
variable (cover' : Set.range i₁'.base ∪ Set.range i₂'.base = Set.univ)
variable (E E' : RingedSpace.ModuleDerived X.left.toRingedSpace)

variable (j₂ : Over.mk (iW ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom))
variable (j₂' : Over.mk (iW ≫ X.hom) ⟶ Over.mk (i₂' ≫ X.hom))
variable (square : IsPullback j₂.left j₂'.left i₂ i₂')
variable (intersection :
  j₂' ≫ (Over.homMk i₂' : Over.mk (i₂' ≫ X.hom) ⟶ X) =
    (Over.homMk iW : Over.mk (iW ≫ X.hom) ⟶ X))

end

end AlgebraicGeometry.LocalizedChern

