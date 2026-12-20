/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Products of schemes over a field

The projections from the product of two schemes over `k` exhibit its underlying scheme
as the pullback of their structure morphisms to `Spec k`. The lemma `productIsPullback`
expresses this square using the forgetful functor from schemes over `k` to schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The product projections over a field form a pullback square against the maps to the
terminal scheme over that field. -/
theorem productIsPullback (X : SchemeOverField k) {Y : SchemeOverField k}
    (g : Y ⟶ ⊤_ (SchemeOverField k)) :
    IsPullback ((Limits.prod.fst : X ⨯ Y ⟶ X).left)
      ((Limits.prod.snd : X ⨯ Y ⟶ Y).left) (terminal.from X).left g.left := by
  have hg : terminal.from Y = g := Subsingleton.elim _ _
  simpa only [Over.forget_obj, Over.forget_map, hg] using
    (IsPullback.of_hasBinaryProduct' X Y).map (Over.forget _)

end AlgebraicGeometry.SchemeOverField
