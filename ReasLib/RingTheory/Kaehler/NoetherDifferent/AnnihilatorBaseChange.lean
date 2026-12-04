/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.Kaehler.NoetherDifferent.OpenImmersion

/-!
# Noether differents and scalar extension

This module re-exports the Noether different, open immersions of schemes, and
linear isomorphism results. It also makes available the scoped module structure
on a tensor product in which scalars act on the right factor.
-/

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct TensorProduct.Right

universe u v

namespace KaehlerDifferential

end KaehlerDifferential
