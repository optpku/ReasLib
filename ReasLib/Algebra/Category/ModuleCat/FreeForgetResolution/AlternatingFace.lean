/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.Contraction
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.AlternatingFace.ModuleCat

/-!
@stack 0G5T

# Alternating-face complexes of free-forgetful resolutions

This leaf owns the alternating-face chain complex and its canonical quasi-isomorphic augmentation.
The underlying simplicial contraction used by the criterion lives in `Contraction`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open AlgebraicTopology

universe u

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]

end CategoryTheory.ModuleCat.FreeForgetResolution
