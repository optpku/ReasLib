/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction

/-!
# Restriction of modules along étale morphisms of algebraic spaces

For an étale morphism `f : X ⟶ Y`, restriction of `𝒪_Y`-modules along the site functor
`j = etaleRestriction f` is the sheaf of modules `𝒢|_{X_étale}` with sections over `U` equal
to sections of `𝒢` over `jU`. A reducible postcomposition carrier supplies those sections
definitionally and is identified with `etaleRestriction` by `restrictPostcomposeIso`.
Restriction is isomorphic to module pullback `f^*` and, on underlying sheaves, to
`etaleRestrictionSheaf` and hence to `f_small⁻¹`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Modules
