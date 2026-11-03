/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibrewise criteria for morphisms of categories fibred in groupoids

For morphisms of categories fibred in groupoids, faithfulness, full faithfulness, and equivalence
can all be checked fibrewise.  In this setting an equivalence of total categories also upgrades
canonically to an equivalence over the base.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

variable {X Y : FiberedCategoryOver.Groupoids C}
variable (F : X ⟶ Y)

/- Proof strategy: apply the general `FiberedCategoryOver.faithful_iff_fiberwise` criterion to
the image of `F` under the canonical forgetful pseudofunctor to fibred categories. -/

/- Proof strategy: apply the general `FiberedCategoryOver.fullyFaithful_iff_fiberwise` criterion
to the canonical forgetful morphism. -/

/- Proof strategy: the reverse direction follows from
`FiberedCategoryOver.exists_equivalence_of_fiberwise` after forgetting the resulting
bicategorical equivalence to total categories. Forward, use total full faithfulness and correct an
arbitrary total preimage into the required fibre by a cartesian lift of the base isomorphism; in
groupoid fibres that cartesian arrow is an isomorphism. -/

/- Proof strategy: use `isEquivalence_iff_fiberwise` to obtain fibrewise equivalences and apply
`FiberedCategoryOver.exists_equivalence_of_fiberwise` to the canonical forgetful morphism. -/

/- Proof strategy: forget the bicategorical owner returned by
`toFunctor.existsEquivalence`, or apply the heterogeneous fiberwise compatibility theorem. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
