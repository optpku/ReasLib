/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction

/-!
# Computations for based relative and absolute inertia

This leaf exposes the total categories and projections of the based inertia
owners, and the total functors underlying their canonical forgetful maps.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

/-- The total category of based relative inertia is the neutral relative-inertia category. -/
@[simp, stacks 034I "based relative-inertia total category"]
theorem relativeInertia.obj (F : X ⥤ᵇ Y) :
    (relativeInertia F).obj = CategoryTheory.RelativeInertia F.toFunctor := rfl
/- Proof strategy: unfold `relativeInertia` and `BasedCategory.ofFunctor`. -/

/-- The based relative-inertia projection is the neutral relative-inertia projection. -/
@[simp, stacks 034I "based relative-inertia projection"]
theorem relativeInertia.p (F : X ⥤ᵇ Y) :
    (relativeInertia F).p =
      CategoryTheory.RelativeInertia.projection F.toFunctor X.p := rfl
/- Proof strategy: unfold `relativeInertia` and `BasedCategory.ofFunctor`. -/

/- The bundled projection has the same object and arrow formulas as the neutral owner. -/
/-- The based relative-inertia projection sends an object to the base of its underlying object. -/
@[simp, stacks 034I "based relative-inertia projection on objects"]
theorem relativeInertia.p.obj (F : X ⥤ᵇ Y) (A : (relativeInertia F).obj) :
    (relativeInertia F).p.obj A = X.p.obj A.obj := rfl

/-- The based relative-inertia projection sends an arrow to the base of its underlying inertia
arrow. -/
@[simp, stacks 034I "based relative-inertia projection on arrows"]
theorem relativeInertia.p.map (F : X ⥤ᵇ Y)
    {A B : (relativeInertia F).obj} (φ : A ⟶ B) :
    (relativeInertia F).p.map φ = X.p.map (CategoryTheory.RelativeInertia.hom φ) := rfl

/- Proof strategy: unfold `inertia`, `relativeInertia`, `BasedCategory.toBase`, and the neutral
relative-inertia specialization. -/

/- Proof strategy: unfold `inertia`, `relativeInertia`, and `BasedCategory.toBase`. -/

/- Proof strategy: unfold `RelativeInertia.forget`. -/

/- Proof strategy: unfold `Inertia.forget` and `RelativeInertia.forget`. -/

end BasedCategory
end CategoryTheory
