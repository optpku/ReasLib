/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import ReasLib.AlgebraicGeometry.Correspondence.Tensor

/-!
# Braided monoidal categories and correspondences over a field

This module re-exports braided monoidal category theory together with the
correspondence imports. The categorical API supplies braidings that exchange the two
factors of a tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

end AlgebraicGeometry.Correspondence
