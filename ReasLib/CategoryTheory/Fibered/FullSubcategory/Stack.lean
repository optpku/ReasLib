/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Fiber
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stack criteria for full subcategories

This module owns the reusable criterion behind the full-subcategory stack argument.  The
property is stated on the inverse image in each fiber, so it is independent of a particular
cover presentation or of any auxiliary descent-data transport construction.
-/

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

open _root_.CategoryTheory.Functor Functor.Fiber

variable {C : Type u₁} {X : Type u₂} [Category.{v₁} C] [Category.{v₂} X]

namespace ObjectProperty

/-! ## Fiberwise closure predicates -/

/-- The fiberwise inverse image of an object property `P` over an object `U : C`. -/
def fiber (P : ObjectProperty X) (p : X ⥤ C) (U : C) : ObjectProperty (p.Fiber U) :=
  P.inverseImage (fiberInclusion : p.Fiber U ⥤ X)

namespace IsStableUnder

/-- `P` is stable under every strongly cartesian pullback, up to isomorphism in the source
fiber. This choice-free predicate is the canonical owner of pullback stability. -/
@[stacks 04TU "choice-free cartesian pullback stability"]
def CartesianPullback (P : ObjectProperty X) (p : X ⥤ C) : Prop :=
  ∀ ⦃R S : C⦄ (f : R ⟶ S) ⦃a b : X⦄ (φ : a ⟶ b)
    [p.IsStronglyCartesian f φ] (_ : P b),
    (P.fiber p R).isoClosure
      (⟨a, IsHomLift.domain_eq p f φ⟩ : p.Fiber R)

/-- Stability under the pullbacks selected by the canonical cleavage, expressed fiberwise. -/
def Pullback (P : ObjectProperty X) (p : X ⥤ C) [p.IsFibered] : Prop :=
  ∀ ⦃U V : C⦄ (f : V ⟶ U) (x : p.Fiber U) (_ : P x.1),
    (P.fiber p V).isoClosure (f⁎[Functor.Cleavage.ofIsFibered p] x)

end IsStableUnder

namespace Fiberwise

/-- The fiberwise `isoClosure` of `P` is local for the covering topology `J`, with reindexing
computed by the specified cleavage. This is the choice-parametric owner of fiberwise locality. -/
@[stacks 04TU "choice-parametric fiberwise locality"]
def IsLocal (P : ObjectProperty X) (J : GrothendieckTopology C)
    {p : X ⥤ C} (chi : p.Cleavage) : Prop :=
  ∀ ⦃U : C⦄ (S : J.Cover U) (x : p.Fiber U)
    (_ : ∀ I : S.Arrow, (P.fiber p I.Y).isoClosure (I.f⁎[chi] x)),
    (P.fiber p U).isoClosure x

end Fiberwise

/-- The canonical-cleavage specialization of fiberwise locality. -/
@[stacks 04TU "canonical fiberwise locality"]
def IsFiberwiseLocal (P : ObjectProperty X) (J : GrothendieckTopology C)
    (p : X ⥤ C) [p.IsFibered] : Prop :=
  Fiberwise.IsLocal P J (Functor.Cleavage.ofIsFibered p)

namespace FullSubcategory

/-! ## The stack criterion -/

end FullSubcategory
end ObjectProperty

/-! ## Stable public checks -/

end CategoryTheory
