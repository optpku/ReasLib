/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.Tensor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open CategoryTheory.DerivedCategory TopologicalSpace

universe u

/- Lemma 75.22.2: let `S` be a scheme and let `B` be a Noetherian algebraic space
over `S`. Let `f : X ⟶ B` be a morphism of algebraic spaces which is locally of
finite type and quasi-separated. If `E` is a perfect object of `D(𝒪_X)` and `G`
is a bounded complex of coherent `𝒪_X`-modules that are flat over `B` with
support proper over `B`, then
`K = (Modules.moduleDerivedPushforward f).obj (DerivedTensor.Right.obj E (DerivedCategory.Q.obj G))`
is a perfect object of `D(𝒪_B)`. -/

