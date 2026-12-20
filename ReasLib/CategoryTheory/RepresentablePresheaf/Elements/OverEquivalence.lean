/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Elements
public import ReasLib.CategoryTheory.Comma.Over.FullyFaithful
public import ReasLib.CategoryTheory.RepresentablePresheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Elements of a representable presheaf and slices

The opposite category of elements of a representable presheaf is canonically equivalent to the
corresponding slice category. This lightweight leaf is independent of the fibred-category
packaging in `RepresentablePresheaf.Elements.Fibered`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Opposite CategoryOfElements
open scoped RepresentablePresheaf

variable {C : Type u} [Category.{v} C]

namespace RepresentablePresheaf.Elements

/-- Example 4.38.7 (Stacks 0044): the opposite category of elements of the representable
presheaf `h[X]` is canonically equivalent to the slice category `Over X`. -/
@[stacks 0044 "elements of a representable presheaf"]
noncomputable def overEquivalence (X : C) :
    h[X].Elementsᵒᵖ ≌ Over X :=
  (Functor.Elements.costructuredArrowYonedaEquivalence h[X]).trans
    (CostructuredArrow.overEquivalence.ofFullyFaithful yoneda X)

namespace overEquivalence

end overEquivalence
end RepresentablePresheaf.Elements
end CategoryTheory
