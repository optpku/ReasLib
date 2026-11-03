/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Weakly.Flat
public import ReasLib.RingTheory.RingHom.Flat.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change, composition, and descent for weakly etale maps

This leaf owns the tensor-square flatness operations and the corresponding weakly-etale
consequences used by the tower lemmas.

@stack 092H
@stack 092J
@stack 092K
@stack 092L
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorSquare

end Algebra.TensorSquare

namespace Algebra.WeaklyEtale

end Algebra.WeaklyEtale
