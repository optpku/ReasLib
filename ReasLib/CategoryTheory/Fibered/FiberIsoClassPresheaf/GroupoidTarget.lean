/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Groupoid-target action on fiberwise isomorphism classes

This leaf specializes the cartesian action to arbitrary based functors whose
target is fibred in groupoids, where cartesian preservation is automatic. It
retains the universe-polymorphic interface of the cartesian owner: morphism
universes are independent in the unlifted API, and unrelated object universes
are handled by a common ambient lift.
-/

@[expose] public section

universe w u v uS uX uY uZ vX vY vZ

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor

private theorem fiberIsoClass_eq_of_hom
    {S : Type uY} [Category.{vY} S] {p : S ⥤ C}
    [Functor.IsFibered.InGroupoids p] {U : C} {x y : p.Fiber U} (φ : x ⟶ y) :
    (Quotient.mk'' x : isomorphismClasses.obj (Cat.of (p.Fiber U))) =
      Quotient.mk'' y := by
  have cartesianAt {R T : C} {a b : S} (f : R ⟶ T) (g : a ⟶ b)
      (h : p.IsHomLift f g) : p.IsCartesian f g := by
    cases h
    exact Functor.IsFibered.InGroupoids.all_isCartesian g
  letI : p.IsHomLift (𝟙 U) φ.val := φ.property
  letI : p.IsHomLift (𝟙 U) (𝟙 x.val) := IsHomLift.id x.property
  letI : p.IsHomLift (𝟙 U) (𝟙 y.val) := IsHomLift.id y.property
  letI : p.IsCartesian (𝟙 U) φ.val := cartesianAt _ _ φ.property
  obtain ⟨ψ, ⟨hψ, hψφ⟩, _⟩ :=
    Functor.IsCartesian.universal_property (p := p) (f := 𝟙 U) (φ := φ.val) (𝟙 y.val)
  letI := hψ
  have hφψ : φ.val ≫ ψ = 𝟙 x.val := by
    apply Functor.IsCartesian.ext p (𝟙 U) φ.val
    simp only [Category.assoc, hψφ, Category.comp_id, Category.id_comp]
  exact Quotient.sound ⟨{
    hom := φ
    inv := ⟨ψ, hψ⟩
    hom_inv_id := Subtype.ext hφψ
    inv_hom_id := Subtype.ext hψφ }⟩

section SameObjectUniverse

variable {X : BasedCategory.{vX, uS} C}
variable {Y : BasedCategory.{vY, uS} C}
variable {Z : BasedCategory.{vZ, uS} C}

namespace fiberIsoClassMap

end fiberIsoClassMap

end SameObjectUniverse

section DifferentObjectUniverses

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}

/- Data audit: this is a thin specialization of the explicit cartesian owner. It introduces no
new witness choice or proof field. -/

end DifferentObjectUniverses

end BasedFunctor

end CategoryTheory
