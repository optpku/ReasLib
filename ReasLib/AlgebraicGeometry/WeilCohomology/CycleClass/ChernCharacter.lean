/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.CycleClass
public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Rational Chow rings for Chern character comparisons

Tensoring an integral Chow ring with `ℚ` gives its rationalization. This
module constructs the scalar-extended pullback and the codimension pieces
as images of the corresponding tensor products. It extends an integral
cycle-class map to rational cohomology coefficients and transports the map
along a chosen rational Chow ring isomorphism.
-/

@[expose] public section

open Algebra.TensorProduct AlgebraicGeometry CategoryTheory
open scoped BigOperators TensorProduct

noncomputable section

universe u v w x y z q

namespace WeilCohomology

namespace RationalK0

end RationalK0

/-- The scalar extension of an integral Chow ring from `ℤ` to `ℚ`. -/
abbrev RationalChow {C : Type u} (CH₀ : C → Type x) [∀ X, CommRing (CH₀ X)] (X : C) :=
  TensorProduct ℤ ℚ (CH₀ X)

namespace RationalChow

/-- The canonical map from an integral Chow ring to its rationalization. -/
noncomputable def rationalization
    {C : Type u} (CH₀ : C → Type x) [∀ X, CommRing (CH₀ X)] (X : C) :
    CH₀ X →+* RationalChow CH₀ X :=
  includeRight.toRingHom

/-- The canonical rational extension of a ring homomorphism from an integral Chow ring
to a `ℚ`-algebra. -/
noncomputable def extend
    {C : Type u} (CH₀ : C → Type x) [∀ X, CommRing (CH₀ X)] {X : C}
    {R : Type y} [Ring R] [Algebra ℚ R]
    (f : CH₀ X →+* R) : RationalChow CH₀ X →+* R :=
  ((AlgHom.liftEquiv ℤ ℚ (CH₀ X) R) f.toIntAlgHom).toRingHom

/-- The rationalized pullback induced by an integral graded Chow pullback. -/
noncomputable def pullback
    {C : Type u} [Category.{v} C] (CH₀ : C → Type x) [∀ X, CommRing (CH₀ X)]
    (CHgrade : ∀ X, ℤ → Submodule ℤ (CH₀ X)) [∀ X, GradedAlgebra (CHgrade X)]
    (cyclePullback : ∀ {X Y : C}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X)
    {X Y : C} (f : X ⟶ Y) : RationalChow CH₀ Y →+* RationalChow CH₀ X :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (cyclePullback f).toAlgHom.toIntAlgHom).toRingHom

/-- The rationalized codimension-`i` part of an integral graded Chow ring. -/
noncomputable def grade
    {C : Type u} (CH₀ : C → Type x) [∀ X, CommRing (CH₀ X)]
    (CHgrade : ∀ X, ℤ → Submodule ℤ (CH₀ X)) (X : C) (i : ℕ) :
    Submodule ℤ (RationalChow CH₀ X) :=
  LinearMap.range (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
    (CHgrade X (i : ℤ)).subtype)

end RationalChow

namespace RationalChernCharacterComparison

end RationalChernCharacterComparison

namespace CycleClass

/-- Extend an integral cycle-class map to the selected rational Chow model. -/
noncomputable def rationalApp
    {C : Type u} [Category.{v} C]
    {CH₀ : C → Type x} [∀ X, CommRing (CH₀ X)]
    {CHgradeZ : ∀ X, ℤ → Submodule ℤ (CH₀ X)}
    [∀ X, GradedAlgebra (CHgradeZ X)]
    {cyclePullback : ∀ {X Y : C}, (X ⟶ Y) → CHgradeZ Y →ₐᵍ[ℤ] CHgradeZ X}
    {H : Cᵒᵖ ⥤ RingCat.{z}} {Hdiag : ∀ X, ℕ → Submodule ℤ (H.obj (Opposite.op X))}
    [∀ X, Algebra ℚ (H.obj (Opposite.op X))]
    (gamma : CycleClass CH₀ CHgradeZ cyclePullback H Hdiag)
    (CH : Cᵒᵖ ⥤ RingCat.{y})
    (chowModel : ∀ X, RationalChow CH₀ X ≃+* CH.obj (Opposite.op X)) (X : C) :
    CH.obj (Opposite.op X) →+* H.obj (Opposite.op X) :=
  (RationalChow.extend CH₀ (gamma.app X).toRingHom).comp
    (chowModel X).symm.toRingHom

end CycleClass

end WeilCohomology
