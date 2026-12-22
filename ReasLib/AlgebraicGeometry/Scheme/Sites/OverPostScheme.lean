/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Localizing a groupoid fibration at an object

A groupoid-fibred projection `p : 𝒳 ⥤ Over S` induces a functor from the slice
`Over x` to the big site of the scheme `U = (p.obj x).left`. For each standard
topology `τ`, this functor is an equivalence of sites from the inherited slice
site to `(Sch/U)_τ`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CategoryTheory.Functor

/-- The functor `Over x ⥤ Over U` induced by a projection `p : 𝒳 ⥤ Over S`,
where `U = (p.obj x).left`. It is postcomposition with `p` followed by the
iterated-slice comparison `Over (p.obj x) ⥤ Over U`. -/
def overPostScheme {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) (x : 𝒳) :
    Over x ⥤ Over (p.obj x).left :=
  Over.post p ⋙ (p.obj x).iteratedSliceForward

namespace overPostScheme

end overPostScheme

end CategoryTheory.Functor
