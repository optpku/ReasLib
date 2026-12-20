/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections

/-!
# Étale-to-pro-étale comparison of small sites

The inclusion `u : X.Etale ⥤ X.ProEt` of an étale object over `X` into the
small pro-étale site, together with the induced sheaf functors `ε_*` and `ε⁻¹`.
This is the underlying functor of the comparison morphism of sites
`ε : X.ProEt ⟶ X.Etale`.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u u₁ v₁

namespace AlgebraicGeometry.Scheme

/-- The inclusion of the small étale site of `X` into the small pro-étale site,
sending an étale `U / X` to the same object viewed as weakly étale. This is the
underlying functor of the comparison morphism of sites `ε`. -/
abbrev etaleToProEt (X : Scheme.{u}) : X.Etale ⥤ X.ProEt :=
  MorphismProperty.Over.changeProp X etale_le_weaklyEtale le_rfl

end AlgebraicGeometry.Scheme
