/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.PresheafPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small

/-!
# Pullback and small étale restriction of sheaves on groupoid fibrations

An object over a scheme determines inverse image on its big standard sites.
For abelian sheaves in the étale topology, continuous restriction further gives
a sheaf on its small étale site.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor

noncomputable section

universe u a b

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {𝒳 : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
