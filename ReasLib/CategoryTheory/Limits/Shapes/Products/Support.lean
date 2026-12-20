/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Products supported on a subtype

If every factor of a product outside a predicate is a zero object, the full product is
canonically isomorphic to the product over the corresponding subtype.  This file exposes both
directions and their projection formulas, so downstream finite-support arguments can use the
comparison without rebuilding product extensionality proofs.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits.Pi

variable {C : Type u} [Category.{v} C]
variable {ι : Type w}

/-- Restrict a product to the factors satisfying `p`. -/
@[stacks 016R "restriction of an indexed product"]
noncomputable def restrict (X : ι → C) (p : ι → Prop)
    [HasProduct X] [HasProduct (Subtype.restrict p X)] :
    ∏ᶜ X ⟶ ∏ᶜ Subtype.restrict p X :=
  Pi.lift fun i ↦ Pi.π X i.1

/-- The component used to extend a restricted product by its uniquely determined maps to the
zero factors outside `p`. -/
noncomputable def extendComponent (X : ι → C) (p : ι → Prop)
    [HasProduct (Subtype.restrict p X)]
    (h : ∀ i, ¬ p i → IsZero (X i)) (i : ι) :
    (∏ᶜ Subtype.restrict p X) ⟶ X i :=
  @dite ((∏ᶜ Subtype.restrict p X) ⟶ X i) (p i)
    (Classical.propDecidable (p i))
    (fun hi ↦ Pi.π (Subtype.restrict p X) ⟨i, hi⟩)
    (fun hi ↦ (h i hi).from_ _)

/-- Extend a product over a subtype to the full product when all omitted factors are zero. -/
@[stacks 016R "extension of a supported indexed product"]
noncomputable def extend (X : ι → C) (p : ι → Prop)
    [HasProduct X] [HasProduct (Subtype.restrict p X)]
    (h : ∀ i, ¬ p i → IsZero (X i)) :
    (∏ᶜ Subtype.restrict p X) ⟶ ∏ᶜ X :=
  Pi.lift (extendComponent X p h)

end CategoryTheory.Limits.Pi
