/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Reduction
public import ReasLib.Algebra.Homology.HomologicalComplex.Bockstein
public import ReasLib.LinearAlgebra.ProductRange

/-!
# The reduced coordinate pair of the integer-indexed eta complex

In divided-differential coordinates, the source term of the Berthelot-Ogus eta complex consists
of `x` such that `d x = f • y`.  Modulo `f`, the canonical pair is therefore

`x ↦ (x, y) : eta(f, K)^i / f ⟶ K^i / f × K^(i + 1) / f`.

These two target factors are the coordinate forms of
`f^i K^i / f^(i + 1) K^i` and `f^(i + 1) K^(i + 1) / f^(i + 2) K^(i + 1)`.
This formulation works uniformly in every integer degree.

@stack 0F7W
@stack 0F7Z
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int.Pair

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.Pair

namespace CochainComplex.BerthelotOgus.Int.Reduction.Pair

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.Reduction.Pair
