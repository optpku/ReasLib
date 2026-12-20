/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# Restriction on the small pro-étale site

For a weakly étale morphism `j : U ⟶ X`, composition with `j` sends a weakly
étale scheme over `U` to a weakly étale scheme over `X`. The functor
`ProEt.restriction j` implements this postcomposition on the small pro-étale
sites.
-/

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
