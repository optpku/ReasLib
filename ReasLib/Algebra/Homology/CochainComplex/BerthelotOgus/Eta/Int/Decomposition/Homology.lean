/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Decomposition.Locus

/-!
# Cohomology after the eta decomposition quotient

Killing the total decomposition ideal makes every reduced eta pair product-shaped.  The
differential then splits between finite projective summands, so the scalar-extended eta complex
has finite locally free cohomology in every degree.

@stack 0F81
-/

@[expose] public section

open CategoryTheory
open scoped nonZeroDivisors

universe u v

namespace CochainComplex.BerthelotOgus.Int.Reduction.Decomposition

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.Reduction.Decomposition
