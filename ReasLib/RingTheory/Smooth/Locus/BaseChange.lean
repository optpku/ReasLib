/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Flat
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

@[expose] public section

/-!
# Flat Base Change of Smooth Loci

This leaf owns the inverse-image description of the smooth locus after a flat
tensor-product base change.  The right tensor algebra is selected through the
shared scoped owner, avoiding a competing global tensor-product instance.
-/

open scoped TensorProduct
open scoped Algebra.TensorProduct.Right

universe u v w

namespace Algebra

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R'] [FinitePresentation R S] [Module.Flat R R']

end Algebra
