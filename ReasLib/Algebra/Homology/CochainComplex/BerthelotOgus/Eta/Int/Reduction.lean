/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int
public import ReasLib.Algebra.Homology.HomologicalComplex.CanonicalRows
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal
public import ReasLib.RingTheory.Ideal.Principal
public import Mathlib.Algebra.Category.ModuleCat.Images

/-!
# Reduction of the integer-indexed Berthelot-Ogus eta complex

For the divided-differential model `Int.eta f K hK`, an element in degree `i` is already an
element `x : K.X i` whose differential is divisible by `f`.  Its reduction modulo `(f)` is
therefore canonically a cycle of `K / fK`.  This construction works uniformly in every integer
degree and does not use a natural-number truncation or degree-dependent powers of `f`.

The quotient complexes are supplied by `HomologicalComplex.ModIdeal`.  This file adds only the
eta-specific inclusion into the ambient complex, its factorization through cycles and homology,
and the boundary presentation from the source remark.

@stack 0F7S
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int.Reduction

variable {A : Type u} [CommRing A]

/-- The divided-differential eta term includes canonically into the corresponding term of the
ambient complex. -/
@[stacks 0F7S "eta-term inclusion into the ambient complex"]
def inclusionLinear (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ) :
    term f K i →ₗ[A] K.X i :=
  (term f K i).subtype

end CochainComplex.BerthelotOgus.Int.Reduction
