/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Support dimension of short exact sequences

The support dimension is a property of modules, independent of the
Hilbert--Samuel construction.  This leaf provides the short-exact-sequence
formula in the namespace of its canonical owner, `Module.supportDim`.
-/

@[expose] public section

universe u v

open CategoryTheory
open CategoryTheory.ShortComplex

namespace Module

/- The support dimension is defined as the order-theoretic Krull dimension of
the support.  Full support therefore identifies it with the ambient spectrum;
this is useful independently of finite generation. -/

/- The quotient version packages the support-intersection computation for a
finite module.  It is the reusable owner behind principal-quotient arguments. -/

end Module
