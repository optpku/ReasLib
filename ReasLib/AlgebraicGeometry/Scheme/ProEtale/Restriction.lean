/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace ProEt

variable {U X : Scheme.{u}}

/-- Composition with a weakly étale morphism `j : U ⟶ X` sends the small
pro-étale site of `U` to the small pro-étale site of `X`; this is the
site-level restriction functor. -/
abbrev restriction (j : U ⟶ X) [WeaklyEtale j] : U.ProEt ⥤ X.ProEt :=
  MorphismProperty.Over.map (P := @WeaklyEtale) (Q := (⊤ : MorphismProperty Scheme))
    (f := j) (inferInstance : WeaklyEtale j)

end ProEt

end AlgebraicGeometry.Scheme
