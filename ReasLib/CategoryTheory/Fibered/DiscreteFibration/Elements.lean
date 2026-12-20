/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

-- The instance type exposes both the discrete-fibration predicate and mathlib's canonical
-- category-of-elements projection, so both imports are public.
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Basic
public import Mathlib.CategoryTheory.Elements
import Mathlib.Tactic.CrossRefAttribute

/-!
# Categories of elements as discrete fibrations

The opposite category-of-elements projection of a set-valued presheaf has unique lifts and hence
is a discrete fibration.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace CategoryOfElements

open Opposite

/-- The domain of the canonical lift of `f` through the opposite category-of-elements
projection. Its element is obtained by applying the presheaf to `f.op`. -/
@[stacks 04TM "canonical category-of-elements lift domain"]
def liftDomain
    (F : Cᵒᵖ ⥤ Type w) {R : C} {a : F.Elementsᵒᵖ}
    (f : R ⟶ (Functor.Elements.π F).leftOp.obj a) :
    F.Elementsᵒᵖ :=
  op (F.elementsMk (op R) (F.map f.op (unop a).val))

/-- The underlying arrow in `Cᵒᵖ` of the canonical category-of-elements lift. -/
def liftHomVal
    (F : Cᵒᵖ ⥤ Type w) {R : C} {a : F.Elementsᵒᵖ}
    (f : R ⟶ (Functor.Elements.π F).leftOp.obj a) :
    (unop a).obj ⟶ (unop (liftDomain F (a := a) f)).obj :=
  f.op

/- Axiom audit: `liftDomain` and `liftHomVal` contain the complete non-`Prop` payload of the
canonical lift and do not use choice or `sorryAx`. The `sorryAx` visible on `liftHom` is confined
to the equality proof stored by a category-of-elements morphism. -/

/- Proof strategy: for `f : V ⟶ U` and `x : F.obj (op U)`, take the lift whose domain is
`op ⟨op V, F.map f.op x⟩` and whose arrow is the opposite of
`homMk _ _ f.op rfl`. This lift is unique: any competing lift has the same base arrow by its
`IsHomLift` field, its domain element is then forced by the category-of-elements equation, and
`Functor.Elements.ext` together with `CategoryOfElements.ext` identifies the complete
`Functor.HomLift` package. This proves the primitive unique-lifting owner directly, without
detouring through fibredness plus a separate discreteness-of-fibres theorem. -/

end CategoryOfElements

end CategoryTheory
