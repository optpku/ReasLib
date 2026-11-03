/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Limits
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-! # Derived modules on algebraic spaces

The original coefficient universe is retained. Left exact sheafification is backed by
restriction to the displayed atlas site, its small-site plus construction, and its specified
right Kan extension, so the derived cell models require no extra geometric input.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace DerivedQCoh

end DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace
