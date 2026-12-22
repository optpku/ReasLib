/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard

/-!
# Associated modules on small standard scheme sites

This module constructs the structure sheaf and associated-module equivalence
on the small presentation of each of the five standard scheme sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule.StandardSmall

/-- The global-functions presheaf on the small `τ`-site of `S`. -/
abbrev structurePresheaf (τ : StandardTopology) (S : Scheme.{u}) :
    (StandardTopology.Small.site τ S)ᵒᵖ ⥤ RingCat.{u} :=
  Scheme.Over.structurePresheaf (StandardTopology.Small.toOver τ S)

namespace functor

end functor

end AlgebraicGeometry.Scheme.AssociatedModule.StandardSmall
