/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard

/-!
# Picard classes of associated modules on standard big scheme sites
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

variable (τ : StandardTopology) (X : Scheme.{u})

end AlgebraicGeometry.Scheme.AssociatedModule
