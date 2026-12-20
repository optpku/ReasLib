/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Core

/-!
# Modifications of based cospan transformations

This file defines modifications between universe-polymorphic based cospan transformations,
their category structure, and evaluation at the three vertices of a cospan.
-/

@[expose] public section

namespace CategoryTheory

open BasedFunctor

universe u v
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

variable {C : Type u} [Category.{v} C]
variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}

namespace BasedCospanTransform

variable {F₁ : X₁ ⥤ᵇ S₁} {G₁ : Y₁ ⥤ᵇ S₁}
variable {F₂ : X₂ ⥤ᵇ S₂} {G₂ : Y₂ ⥤ᵇ S₂}

/-- A modification between based cospan transformations. It consists of based natural
transformations at the three vertices satisfying the two generating naturality squares. -/
def Hom (psi phi : BasedCospanTransform F₁ G₁ F₂ G₂) :=
  { components : (psi.left ⟶ phi.left) × (psi.right ⟶ phi.right) ×
      (psi.base ⟶ phi.base) //
    (BasedCategory.whiskerRight components.1 F₂ ≫ phi.leftIso.hom =
      psi.leftIso.hom ≫ BasedCategory.whiskerLeft F₁ components.2.2) ∧
    (BasedCategory.whiskerRight components.2.1 G₂ ≫ phi.rightIso.hom =
      psi.rightIso.hom ≫ BasedCategory.whiskerLeft G₁ components.2.2) }

namespace Hom

variable {psi phi chi : BasedCospanTransform F₁ G₁ F₂ G₂}

/-- Construct a modification from three vertex transformations satisfying the two cospan
naturality equations. -/
def mk (left : psi.left ⟶ phi.left) (right : psi.right ⟶ phi.right)
    (base : psi.base ⟶ phi.base)
    (leftNaturality :
      BasedCategory.whiskerRight left F₂ ≫ phi.leftIso.hom =
        psi.leftIso.hom ≫ BasedCategory.whiskerLeft F₁ base)
    (rightNaturality :
      BasedCategory.whiskerRight right G₂ ≫ phi.rightIso.hom =
        psi.rightIso.hom ≫ BasedCategory.whiskerLeft G₁ base) : Hom psi phi :=
  ⟨⟨left, right, base⟩, leftNaturality, rightNaturality⟩

/-- The component of a based cospan modification at the left endpoint. -/
def left (alpha : Hom psi phi) : psi.left ⟶ phi.left :=
  alpha.val.1

/-- The component of a based cospan modification at the right endpoint. -/
def right (alpha : Hom psi phi) : psi.right ⟶ phi.right :=
  alpha.val.2.1

/-- The component of a based cospan modification at the common target. -/
def base (alpha : Hom psi phi) : psi.base ⟶ phi.base :=
  alpha.val.2.2

/-- The left components of a based cospan modification satisfy the naturality equation. -/
theorem leftNaturality (alpha : Hom psi phi) :
    BasedCategory.whiskerRight alpha.left F₂ ≫ phi.leftIso.hom =
      psi.leftIso.hom ≫ BasedCategory.whiskerLeft F₁ alpha.base :=
  alpha.property.1

/-- The right components of a based cospan modification satisfy the naturality equation. -/
theorem rightNaturality (alpha : Hom psi phi) :
    BasedCategory.whiskerRight alpha.right G₂ ≫ phi.rightIso.hom =
      psi.rightIso.hom ≫ BasedCategory.whiskerLeft G₁ alpha.base :=
  alpha.property.2

end Hom

end BasedCospanTransform

end CategoryTheory
