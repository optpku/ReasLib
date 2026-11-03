/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Support

/-!
# Derived quasi-coherent modules supported on a subset

`DerivedQCoh.SupportedOn X T` is the full subcategory of `D(𝒪_X)` on complexes
with quasi-coherent cohomology supported on `T ⊆ Points X`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

namespace SupportedOn

end SupportedOn

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
