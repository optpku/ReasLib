/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.LocalRing
public import ReasLib.LinearAlgebra.QuotientByIdeal.Tensor
import StacksCheckRecall

/-!
# Ideal-coordinate support for Lemma 10.110.3

@stack 00OA
-/

@[expose] public section

universe u

open IsLocalRing

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

@[stacks 00OA "closed-fiber quotient-map tensor injectivity"]
#check @LinearMap.quotientMapByIdeal_injective_iff_lTensor_injective

end
