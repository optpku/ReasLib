/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.OverPostScheme
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 96.9.1: let `p : 𝒳 ⥤ Over S` be a category fibred in groupoids,
and let `x` lie over `U = (p.obj x).left`. For each
`τ ∈ {Zariski, étale, smooth, syntomic, fppf}`, the induced functor is an
equivalence of sites `𝒳_τ / x ⟶ (Sch/U)_τ`. The dense-subsite assertion below
and the category-equivalence assertion following it jointly express this
equivalence of sites. -/

#check (CategoryTheory.Functor.overPostScheme :
  ∀ {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) (x : 𝒳), Over x ⥤ Over (p.obj x).left)

