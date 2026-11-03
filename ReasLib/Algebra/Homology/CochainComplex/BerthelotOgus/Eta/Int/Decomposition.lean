/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Reduction.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.LinearAlgebra.ProductRange.SplittingLocus
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.FinitePresentation

/-!
# Decomposition ideals for integer-indexed eta complexes

The splitting locus is attached to the canonical eta domain.  For a termwise finite-free complex
and a nonzerodivisor, `degreeIdeal` uses `finiteFreeDomain` and exposes no regularity proof or
principal-ideal hypothesis in its data.  The total ideal is the supremum over all integer degrees.
@stack 0F81
@stack 0GSW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped nonZeroDivisors

noncomputable section

universe u v w

namespace CochainComplex.BerthelotOgus.Int.Reduction.Decomposition

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int.Reduction.Decomposition
