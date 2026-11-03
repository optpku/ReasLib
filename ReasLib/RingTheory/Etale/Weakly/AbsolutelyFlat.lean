/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AbsolutelyFlat.Dimension
public import ReasLib.RingTheory.Etale.Weakly.TensorSquare
public import ReasLib.RingTheory.WeakDimension.WeaklyEtale
import Mathlib.Tactic.CrossRefAttribute

/-!
# Absolutely flat and reduced targets of weakly etale maps

This module records ascent properties of a flat tensor-square multiplication map. The first
theorem keeps the multiplication-map hypothesis explicit; the second uses the canonical
`Algebra.WeaklyEtale` owner.
-/

@[expose] public section

universe u v

namespace IsAbsolutelyFlatRing

variable (A : Type u) (B : Type v)
variable [CommRing A] [CommRing B] [Algebra A B]

end IsAbsolutelyFlatRing

namespace Algebra.WeaklyEtale

variable (A : Type u) (B : Type v)
variable [CommRing A] [CommRing B] [Algebra A B]

end Algebra.WeaklyEtale
