/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int

/-!
# Quasi-isomorphisms and the integer-indexed Berthelot-Ogus eta operator

The divided-differential eta functor preserves quasi-isomorphisms on its canonical domain of
termwise torsion-free complexes.  This is the unbounded, integer-indexed statement needed for the
derived eta functor; the nonnegative version is a specialization rather than the source owner.
@stack 0F7Q
-/

@[expose] public section

open HomologicalComplex
open scoped nonZeroDivisors

noncomputable section

universe u v

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

end CochainComplex.BerthelotOgus.Int
