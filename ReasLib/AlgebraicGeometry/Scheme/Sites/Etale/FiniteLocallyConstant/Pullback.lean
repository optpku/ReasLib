/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteTypeMonodromy
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup

/-!
# Pullback and monodromy of finite locally constant étale sheaves

This module brings together inverse image for locally constant étale
sheaves, the equivalences with discrete continuous representations, and
the étale fundamental group. For a morphism `f : Y ⟶ X`, these are the
ingredients for relating inverse image of sheaves to restriction of the
group action along the homomorphism induced by `f` at compatible
geometric base points.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.Action.ModuleCat
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {Y X : Scheme.{u}} (f : Y ⟶ X)
variable (Λ : Type (u + 1)) [Ring Λ]

end AlgebraicGeometry.Scheme
