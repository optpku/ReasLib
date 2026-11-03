/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- The concrete canonical slice models are owned by the neutral data layer.
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable categories fibred in groupoids

The equivalence-invariant property of being represented by a canonical slice fibration in the
ordinary fixed bicategory.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/-
Abstraction choice for ordinary representability:

The property is equivalence-invariant object data, not a structure whose witness should be found
by typeclass search. Accordingly `IsRepresentable` is a direct `ObjectProperty` on the ordinary
fixed bicategory `FiberedCategoryOver.Groupoids C`, defined using the canonical bicategorical
equivalence `X ≌ slice U`.

`IsRepresentable.eq_equivalenceClosure` identifies this property with the equivalence closure of
the family `U ↦ slice U`. Thus the generic `ObjectProperty.IsClosedUnderEquivalences` API, rather
than a parallel specialized transport lemma, owns invariance under bicategorical equivalence.
Universe-resized and heterogeneous presentations live in the narrow `Lifted` and `OverBase`
companions.
-/

/- Proof strategy: unfold `IsRepresentable`. -/

/- Proof strategy: apply the forward direction of `IsRepresentable.iff_exists_equivalence X`. -/

/- Proof strategy: extensionality in `X`, use `IsRepresentable.iff_exists_equivalence`, and expand
`ObjectProperty.prop_equivalenceClosure_iff` together with `ObjectProperty.ofObj_iff`; eliminate
the strict equality identifying the image object with `slice U`. -/

/- Proof strategy: use `IsRepresentable.eq_equivalenceClosure` and the generic closure instance,
or compose the witnessing equivalence with the supplied bicategorical equivalence. -/

/- Proof strategy: apply `IsRepresentable.iff_exists_equivalence` with representing object `U`
and the identity bicategorical equivalence of `slice U`. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
