/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Restriction along an étale morphism

An étale morphism `j : U ⟶ X` induces a functor from the small étale
site of `U` to that of `X`. It sends an étale object over `U` to the
same scheme over `X` by composition with `j`. Precomposition with this
site functor gives restriction of presheaves from `X` to `U`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Composition with an étale morphism `j : U ⟶ X` sends the small étale site of
`U` to the small étale site of `X`. -/
abbrev etaleRestriction (j : U ⟶ X) [Etale j] : U.Etale ⥤ X.Etale :=
  MorphismProperty.Over.map (T := Scheme.{u}) (P := @AlgebraicGeometry.Etale) ⊤
    (f := j) (inferInstance : Etale j)

end AlgebraicGeometry.Scheme
