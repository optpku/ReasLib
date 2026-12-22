/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cocontinuous comma-site comparisons

This file owns the sheaf-topos comparison for the topology on a costructured
arrow category.  The topology and the continuity of its projection are owned
by `CostructuredArrowTopology`; only the additional comma-to-slice data lives
here.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe uC uD vC vD uA

namespace CategoryTheory.CostructuredArrow.CocontinuousOver

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (u : C ⥤ D) (V : D)

/-- The projection, the comma-to-slice functor, the original functor, and the slice
forgetful functor form a commutative square of categories: both composites send `(U, ψ)` to
`u.obj U`, so the square commutes on the nose. -/
instance catCommSq :
    CatCommSq (CostructuredArrow.proj u V) (CostructuredArrow.toOver u V) u (Over.forget V) where
  iso := Iso.refl _

@[simp]
theorem catCommSq_iso :
    CatCommSq.iso (CostructuredArrow.proj u V) (CostructuredArrow.toOver u V) u
      (Over.forget V) = Iso.refl _ :=
  rfl

/-- For `V' → V` in `D / V`, the index category of the pointwise right Kan extension along
`(CostructuredArrow.toOver u V).op` at `V'` is equivalent to the index category of the pointwise
right Kan extension along `u.op` at `V'.left` (the equivalence
`ᵘ_{V'}ℐ → ᵘ'_{V'/V}ℐ` in the proof of Lemma 7.28.5). -/
def structuredArrowEquivalence (V' : Over V) :
    StructuredArrow (Opposite.op V') (CostructuredArrow.toOver u V).op ≌
      StructuredArrow (Opposite.op V'.left) u.op :=
  (costructuredArrowOpEquivalence (CostructuredArrow.toOver u V) V').symm.trans
    ((CostructuredArrow.costructuredArrowToOverEquivalence u V').op.trans
      (costructuredArrowOpEquivalence u V'.left))

end CategoryTheory.CostructuredArrow.CocontinuousOver
