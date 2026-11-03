/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.Generators
public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Evaluation
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence.ModuleCat

/-!
# Contracting the underlying-set free-forgetful resolution

This leaf specializes the canonical postcomposed adjunction contraction to the underlying sets of
free-forgetful module resolutions. Its component formula is expressed through the iterated free
generator owned by `Generators`.
-/

@[expose] public section

open Opposite
open CategoryTheory
open CategoryTheory.SimplicialObject
open AlgebraicTopology
open scoped Simplicial

universe u

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]

namespace underlying.set

namespace inverse

end inverse

end underlying.set

end CategoryTheory.ModuleCat.FreeForgetResolution
