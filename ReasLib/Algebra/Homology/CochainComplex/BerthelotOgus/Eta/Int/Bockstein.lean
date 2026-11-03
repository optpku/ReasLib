/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Reduction
public import ReasLib.Algebra.Homology.HomologicalComplex.Bockstein

/-!
# Comparison from eta reduction to the Bockstein complex

The divided representative of a reduced eta term is a cycle modulo `f`.  Its homology class gives
a canonical morphism from the reduction of the integer-indexed eta complex to the Bockstein
complex of the ambient complex.  The boundary presentation of eta reduction identifies this
morphism as a quasi-isomorphism.

@stack 0F7T
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int
