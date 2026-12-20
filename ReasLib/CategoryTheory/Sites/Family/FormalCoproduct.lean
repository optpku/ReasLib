/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Sites.Family

/-!
# Semi-representable families as formal coproducts

Semi-representable families are modeled by formal coproducts. Their fixed-target
form is a formal coproduct in a slice category, with a comparison to the indexed
families used for covering families.
-/

@[expose] public section

universe w v u v' u' v'' u''

namespace CategoryTheory

open CategoryTheory.Limits

namespace SemiRepresentableFamily

/-- Scoped notation for a semi-representable family, using mathlib's formal coproduct owner. -/
scoped notation "SR(" C ")" => _root_.CategoryTheory.Limits.FormalCoproduct C

end SemiRepresentableFamily

open scoped CategoryTheory.SemiRepresentableFamily

namespace SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/-- A semi-representable family over `X` is a formal coproduct in `C / X`. -/
@[stacks 01G0 "fixed-target semi-representable family"]
abbrev OverFamily (X : C) :=
  SR(CategoryTheory.Over X)

end SemiRepresentableFamily

namespace SemiRepresentableFamily

/-- Scoped notation for a semi-representable family with a fixed target. -/
scoped syntax "SR(" term ", " term ")" : term

scoped macro_rules
  | `(SR($C, $X)) => `(SemiRepresentableFamily.OverFamily (C := $C) $X)

end SemiRepresentableFamily

namespace SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

namespace OverFamily

/-- The singleton fixed-target family associated to one arrow `f : U ⟶ X`. -/
abbrev singleton {X U : C} (f : U ⟶ X) : SR(C, X) :=
  (FormalCoproduct.incl (CategoryTheory.Over X)).obj (CategoryTheory.Over.mk f)

/-- Build a fixed-target semi-representable family from an indexed family of arrows into `X`. -/
abbrev ofArrows {X : C} {I : Type w} (U : I → C) (π : ∀ i : I, U i ⟶ X) : SR(C, X) :=
  FormalCoproduct.ofArrows U π

end OverFamily
end SemiRepresentableFamily

end CategoryTheory
