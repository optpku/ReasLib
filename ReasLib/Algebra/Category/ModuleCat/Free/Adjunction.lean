/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Universe-polymorphic free modules

This leaf provides the free-forget adjunction when the ring and the module
carrier live in independent universes. The object and map data are explicit
finitely supported functions; only functoriality and adjunction laws are
deferred proof obligations.

@stack 01D9
-/

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.ModuleCat.Free

variable (R : Type u) [Ring R]

/-- The free `R`-module on a type in the common universe containing both the
ring and the generators. -/
@[stacks 01D9 "universe-polymorphic free-module object"]
abbrev obj (X : Type (max u v)) : ModuleCat.{max u v} R :=
  ModuleCat.of R (X →₀ R)

/-- The map of free modules induced by a map of generators. -/
@[stacks 01D9 "free-module map on generators"]
def map {X Y : Type (max u v)} (f : X ⟶ Y) : obj R X ⟶ obj R Y :=
  ModuleCat.ofHom (Finsupp.lmapDomain R R f)

/- Proof strategy: apply `ModuleCat.hom_ext` and evaluate the two
`Finsupp.lmapDomain` maps pointwise. -/

/- Proof strategy: apply `ModuleCat.hom_ext` and use functoriality of
`Finsupp.lmapDomain`. -/

/- Proof strategy: unfold `functor`, `map`, and `mk`, then use
`Finsupp.mapDomain_single`. -/

/- Proof strategy: unfold `desc` and `mk`, then use `Finsupp.lift_apply` and
`Finsupp.sum_single_index`. -/

/- Proof strategy: apply `ModuleCat.hom_ext` followed by
`Finsupp.lhom_ext'`, using `h` on each generator. -/

/- Proof strategy: apply `hom_ext` and `desc_mk`. -/

/- Proof strategy: use function extensionality and `desc_mk`. -/

/- Proof strategy: apply `hom_ext` and evaluate both sides with `desc_mk`
and `map_mk`. -/

/- Proof strategy: use function extensionality and evaluate both sides on a
free generator. -/

/- Proof strategy: unfold `counit` and `adjunction`, then identify the
adjunction counit with `desc R (𝟙 M)` and apply `desc_mk`. -/

/- Proof strategy: use `ModuleCat.epi_iff_surjective`; every `m : M` is the
image of the free generator `mk R m` by `counit_mk`. -/

end CategoryTheory.ModuleCat.Free
