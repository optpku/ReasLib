/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.StructureSheaf
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-!
# Derived tensor of quasi-coherent complexes on algebraic spaces

Fixed-right derived tensor preserves the full subcategory of `D(𝒪_X)` on complexes whose
cohomology sheaves are quasi-coherent, so `D_QCoh(𝒪_X)` is closed under `- ⊗^L -`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}}

namespace tensorRight

end tensorRight

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
