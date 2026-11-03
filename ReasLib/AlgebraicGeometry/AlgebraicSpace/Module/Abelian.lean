/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallSheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-! # The abelian category of modules on an algebraic space

The original coefficient universe is retained. Actual small-atlas sheafification supplies the
native sheaf-of-modules adjunction; Mathlib constructs its finite products, kernels and cokernels.
The module category uses that complete native Abelian structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
