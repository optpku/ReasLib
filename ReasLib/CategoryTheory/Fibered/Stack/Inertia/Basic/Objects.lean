/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction.Basic
import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Core
import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell
import ReasLib.CategoryTheory.Fibered.BasedCategory.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
public import
  ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Core
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Elements
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Over
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Reindex
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inertia objects of stacks

Closure of relative and absolute inertia under the stack conditions, and the corresponding
bundled `StackOver` objects. Computations comparing these owners with neutral fibered-category
owners are isolated in `Basic.Comparisons`.
-/

@[expose] public section

universe u v uX vX uY vY w vS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace BasedCategory.Inertia

end BasedCategory.Inertia

namespace BasedCategory.RelativeInertia

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

/-- Cartesian factorization in the source lifts to relative inertia: uniqueness forces the
factor to intertwine the vertical automorphisms. -/
theorem isCartesian [Functor.IsFibered.InGroupoids X.p]
    (F : X ⥤ᵇ Y) {A B : CategoryTheory.RelativeInertia F.toFunctor} (φ : A ⟶ B) :
    (BasedCategory.relativeInertia F).p.IsCartesian
      ((BasedCategory.relativeInertia F).p.map φ) φ := by
  let p := (BasedCategory.relativeInertia F).p
  have lift_iff {A B : CategoryTheory.RelativeInertia F.toFunctor}
      {U V : C} (f : U ⟶ V) (ψ : A ⟶ B) :
      p.IsHomLift f ψ ↔ X.p.IsHomLift f (CategoryTheory.RelativeInertia.hom ψ) := by
    constructor
    · intro h
      letI := h
      exact IsHomLift.of_fac X.p f (CategoryTheory.RelativeInertia.hom ψ)
        (IsHomLift.domain_eq p f ψ)
        (IsHomLift.codomain_eq p f ψ)
        (IsHomLift.fac p f ψ)
    · intro h
      letI := h
      exact IsHomLift.of_fac p f ψ
        (@IsHomLift.domain_eq C X.obj _ _ X.p U V A.obj B.obj f
          (CategoryTheory.RelativeInertia.hom ψ) h)
        (@IsHomLift.codomain_eq C X.obj _ _ X.p U V A.obj B.obj f
          (CategoryTheory.RelativeInertia.hom ψ) h)
        (@IsHomLift.fac C X.obj _ _ X.p U V A.obj B.obj f
          (CategoryTheory.RelativeInertia.hom ψ) h)
  have vertical (A : CategoryTheory.RelativeInertia F.toFunctor) :
      X.p.IsHomLift (𝟙 (X.p.obj A.obj)) A.aut.hom := by
    have h : X.p.map A.aut.hom = 𝟙 (X.p.obj A.obj) := by
      rw [← F.w]
      change Y.p.map (F.toFunctor.map A.aut.hom) = 𝟙 _
      rw [show F.toFunctor.map A.aut.hom = 𝟙 _ from congrArg Iso.hom A.property,
        Y.p.map_id]
    rw [← h]
    infer_instance
  refine { universal_property := ?_ }
  intro Z ψ hψ
  letI : X.p.IsHomLift (X.p.map (CategoryTheory.RelativeInertia.hom φ))
      (CategoryTheory.RelativeInertia.hom ψ) := (lift_iff _ ψ).mp hψ
  obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
    Functor.IsCartesian.universal_property (p := X.p)
      (f := X.p.map (CategoryTheory.RelativeInertia.hom φ))
      (φ := CategoryTheory.RelativeInertia.hom φ) (CategoryTheory.RelativeInertia.hom ψ)
  letI := hχ
  letI := vertical A
  have hZ := IsHomLift.domain_eq X.p (𝟙 (X.p.obj A.obj)) χ
  letI : X.p.IsHomLift (𝟙 (X.p.obj A.obj)) Z.aut.hom := by
    rw [← hZ]
    exact vertical Z
  have hcomm : Z.aut.hom ≫ χ = χ ≫ A.aut.hom := by
    apply Functor.IsCartesian.ext X.p
      (X.p.map (CategoryTheory.RelativeInertia.hom φ)) (CategoryTheory.RelativeInertia.hom φ)
    calc
      (Z.aut.hom ≫ χ) ≫ CategoryTheory.RelativeInertia.hom φ =
          Z.aut.hom ≫ CategoryTheory.RelativeInertia.hom ψ := by
        rw [Category.assoc, hfac]
      _ = CategoryTheory.RelativeInertia.hom ψ ≫ B.aut.hom := ψ.hom.property
      _ = (χ ≫ CategoryTheory.RelativeInertia.hom φ) ≫ B.aut.hom := by rw [hfac]
      _ = χ ≫ (A.aut.hom ≫ CategoryTheory.RelativeInertia.hom φ) := by
        rw [φ.hom.property, Category.assoc]
      _ = (χ ≫ A.aut.hom) ≫ CategoryTheory.RelativeInertia.hom φ :=
        (Category.assoc _ _ _).symm
  refine ⟨CategoryTheory.RelativeInertia.homMk F.toFunctor χ hcomm,
    ⟨(lift_iff _ _).mpr hχ, ?_⟩, ?_⟩
  · apply InducedCategory.hom_ext
    apply Subtype.ext
    exact hfac
  · intro δ hδ
    apply InducedCategory.hom_ext
    apply Subtype.ext
    apply huniq
    exact ⟨(lift_iff _ _).mp hδ.1,
      congrArg (fun τ : Z ⟶ B => CategoryTheory.RelativeInertia.hom τ) hδ.2⟩

end BasedCategory.RelativeInertia

namespace FiberedCategoryOver.RelativeInertia

variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

end FiberedCategoryOver.RelativeInertia

namespace FiberedCategoryOver.Inertia

end FiberedCategoryOver.Inertia

namespace StackOver

end StackOver

end CategoryTheory
