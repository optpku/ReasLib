/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Injective
public import ReasLib.CategoryTheory.Sites.Over.Derived.BaseChange
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Unbounded derived pro-étale pushforwards

K-injective total right-derived direct images of abelian sheaves on pro-étale
sites, and their compatibility with restriction and relocalization.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {S T : Scheme.{u}} (f : T ⟶ S)

end AlgebraicGeometry.Scheme.ProEt
