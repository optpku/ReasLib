/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.SpanRankOperations
public import ReasLib.RingTheory.Flat.Ideal.LocalRing
import StacksCheckRecall

@[expose] public section

open TensorProduct

universe u v w

/- Exercise 111.1.3 (1): for finite modules `M` and `N` over a Noetherian local
ring `A`, the minimal number of generators of `M ⊗[A] N` is the product of
those of `M` and `N`. By NAK, `spanFinrank` equals the dimension modulo the
maximal ideal, as expressed by `IsLocalRing.spanFinrank_eq_finrank_quotient`,
and the dimension after residue-field base change, as expressed by
`TensorProduct.spanFinrank_top_eq_of_residueField`. -/

/- Exercise 111.1.3 (2): if `I` is an ideal with more than one generator, then
the minimal number of generators of `I ^ 2` is strictly smaller than the square
of that of `I`. -/

/- Exercise 111.1.3 (3): if every ideal of `A` is a flat `A`-module, then `A` is
a PID (or a field). -/

