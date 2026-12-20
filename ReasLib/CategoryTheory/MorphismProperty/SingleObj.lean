/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.RingTheory.OreLocalization.OreSet
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphism properties on one-object categories

A submonoid `S : Submonoid R` determines a multiplicative morphism property on the one-object
category `SingleObj R`.  Because composition in `SingleObj R` reverses the displayed
multiplication, categorical left fractions correspond to left Ore data on `S`, while categorical
right fractions correspond to left Ore data on the opposite submonoid `S.op`.

The constructions in this file require only a monoid.  Ring-specific localization and
preadditivity belong to separate layers.
-/

@[expose] public section

open CategoryTheory.MorphismProperty
open OreLocalization

universe u

namespace CategoryTheory.SingleObj

variable {R : Type u} [Monoid R]

/-- The morphism property on `SingleObj R` consisting of the elements of `S : Submonoid R`. -/
@[stacks 0BM1 "multiplicative subsets as morphism properties"]
def submonoidProperty (S : Submonoid R) : MorphismProperty (SingleObj R) :=
  fun _ _ f ↦ f ∈ S

/- Proof strategy: unfold `submonoidProperty`. -/

/- Proof strategy: use `S.one_mem` for identities and `S.mul_mem` for composition, reversing the
two factors with `SingleObj.comp_as_mul`. -/

/- Proof strategy: apply `OreLocalization.nonempty_oreSet_iff` to `S.op`, remove `op`/`unop`, and
use `SingleObj.comp_as_mul`; reversing multiplication identifies its Ore equations with the
square-completion and extension fields of `HasRightCalculusOfFractions`. -/

/- Proof strategy: rewrite `OreLocalization.nonempty_oreSet_iff` and
`SingleObj.comp_as_mul`; the Ore square and right-cancellation clauses are exactly the
`exists_leftFraction` and `ext` fields. -/

/- Proof strategy: unfold `HasRightCalculusOfFractions` and rewrite composition using
`SingleObj.comp_as_mul`. Its fraction-completion and extension fields give the two displayed
conditions, and the same translations define the converse instance. -/

/- Proof strategy: combine `Calculus.left_iff_oreSet` with
`OreLocalization.nonempty_oreSet_iff`; equivalently translate the calculus fields directly using
`SingleObj.comp_as_mul`. -/

/- Proof strategy: use `OreSet.oreNum`, `OreSet.oreDenom`, and `OreSet.ore_eq` for fraction
completion, and `OreSet.ore_right_cancel` for extension. -/

/- Proof strategy: transport the `OreSet S.op` witnesses across `MulOpposite.op` and `unop`, then
use `SingleObj.comp_as_mul`. -/

end CategoryTheory.SingleObj
