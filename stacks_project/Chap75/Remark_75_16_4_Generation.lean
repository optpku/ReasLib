/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Support.Generation

/-!
# Classical generators of perfect supported quasicoherent complexes

A perfect weak generator of `D_QCoh,T(𝒪_X)` on a quasi-compact and quasi-separated
algebraic space, for a closed subset `T` with quasi-compact complement, classically
generates the perfect objects.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

