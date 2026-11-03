/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Refinement
public import ReasLib.CategoryTheory.Sites.Topos.Retraction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.BigProetaleSite

variable {X Y : BigProetaleSite.{u}}
variable (incl : X.carrier ⥤ Y.carrier) (e : incl ⋙ Y.toScheme ≅ X.toScheme)

/-- A scheme-compatible functor between bounded big pro-étale sites is fully faithful. -/
def inclusionFullyFaithful : incl.FullyFaithful :=
  @Functor.FullyFaithful.ofCompFaithful _ _ _ _ _ _ incl Y.toScheme
    Y.fullyFaithful.faithful (X.fullyFaithful.ofIso e.symm)

include e

end AlgebraicGeometry.BigProetaleSite
