/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Slice sections induced by a cleavage

A cleavage on `p : S ⥤ C` sends an object of the fibre over `U` to a cartesian functor
`C/U ⥤ S`.  This file owns that construction independently of Yoneda evaluation.  The object and
morphism actions are determined by the selected cartesian lifts; only functoriality and
cartesianness proofs are deferred.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.Cleavage.SliceSection

variable {p : S ⥤ C}

/-- The arrow between selected pullbacks induced by a morphism in `C/U`. It is the unique
factorization of the cartesian lift over the source slice object through the lift over the
target slice object. -/
@[stacks 0GWI "cleavage slice-section map"]
noncomputable def map (χ : p.Cleavage) {U : C} (x : p.Fiber U)
    {a b : Over U} (φ : a ⟶ b) :
    (χ.reindexObj a.hom x).1 ⟶ (χ.reindexObj b.hom x).1 :=
  -- Local instance justification (defeq pin): use the cartesian witnesses stored by `χ`.
  letI : p.IsStronglyCartesian b.hom (χ.cartesianHom b.hom x) :=
    (χ.reindexLift b.hom x).isStronglyCartesian
  -- Local instance justification (defeq pin): expose the source cartesian lift as a hom lift.
  letI : p.IsHomLift a.hom (χ.cartesianHom a.hom x) :=
    (χ.reindexLift a.hom x).isStronglyCartesian.toIsHomLift
  IsStronglyCartesian.map p b.hom (χ.cartesianHom b.hom x)
    (Over.w φ).symm (χ.cartesianHom a.hom x)

/-!
# Cleavage pullbacks on over-categories

The total-category section above records the chosen reindexing object.  The present namespace
packages the same choice as an actual functor between over-categories.  It is the reusable owner
for cleavage-induced slice pullbacks: object and morphism actions are concrete, while the
universal-property laws are exposed as a small hom-set equivalence and its adjunction.
-/

namespace Pullback

variable {p : S ⥤ C}

/-- The standard-fiber representative of a total-category object. -/
@[stacks 0GWI "cleavage pullback standard fiber"]
abbrev fiber (x : S) : p.Fiber (p.obj x) :=
  Functor.Fiber.mk rfl

/-- The over-object obtained by pulling `A : Over (p.obj x)` back to `x`. -/
@[stacks 0GWI "cleavage pullback object in an over-category"]
noncomputable def obj (χ : p.Cleavage) (x : S) (A : Over (p.obj x)) : Over x :=
  Over.mk (χ.cartesianHom A.hom (fiber (p := p) x))

/-- The underlying total-category arrow induced by a morphism in the base over-category. -/
@[stacks 0GWI "cleavage pullback underlying map"]
noncomputable def mapHom (χ : p.Cleavage) (x : S) {A B : Over (p.obj x)} (g : A ⟶ B) :
    (obj χ x A).left ⟶ (obj χ x B).left :=
  SliceSection.map χ (fiber (p := p) x) g

/- The following declarations expose endpoint transport and cartesianness once, so downstream
users need not rebuild proof-local instances for every chosen cartesian arrow. -/

/-! ### The universal comparison map -/

end Pullback

end Functor.Cleavage.SliceSection

end CategoryTheory
