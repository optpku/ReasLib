/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Pair
public import ReasLib.LinearAlgebra.QuotientByIdeal.Projective

/-!
# Finite-projective visible power modules

For a nonzerodivisor `f`, multiplication by the visible powers of `f` identifies the relevant
power submodules with the original finite free terms.  Their reductions modulo `(f)` are therefore
finite projective over `A / (f)`.
-/

@[expose] public section

open scoped nonZeroDivisors

universe u v

namespace CochainComplex.BerthelotOgus.Nat.Pair

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat.Pair

namespace CochainComplex.BerthelotOgus.Nat.Reduction.Pair

open CochainComplex.BerthelotOgus.Nat.Pair

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Nat.Reduction.Pair
