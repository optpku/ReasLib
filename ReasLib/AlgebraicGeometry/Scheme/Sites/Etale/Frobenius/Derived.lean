/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Identity
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.DerivedSections
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback
public import ReasLib.FieldTheory.Finite.ArithmeticFrobenius
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Radicial
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.FiniteField

/-! # Geometric Frobenius on derived étale module sections -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open Opposite ComplexShape
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

open AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k]

/-- The geometric fibre `X_k̄` of a scheme over a field. -/
abbrev geometricFibre (X : SchemeOverField k) : Scheme.{u} :=
  FieldExtension.baseChange k (AlgebraicClosure k) X.hom

/-- Unfolding of the geometric fibre as field-extension base change to the
algebraic closure. -/
theorem geometricFibre_eq (X : SchemeOverField k) :
    geometricFibre X = FieldExtension.baseChange k (AlgebraicClosure k) X.hom :=
  rfl

variable [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable {Λ : Type u} [Ring Λ]
variable (X : SchemeOverField k)
variable [HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify (geometricFibre X).smallEtaleTopology (ModuleCat.{u} Λ)]
variable [Abelian (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [Abelian (Sheaf (geometricFibre X).smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf (geometricFibre X).smallEtaleTopology (ModuleCat.{u} Λ))]

variable [∀ P : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
    (smallEtalePullback
        (FieldExtension.toSource k (AlgebraicClosure k) X.hom)).op.HasLeftKanExtension P]

variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.SchemeOverField
