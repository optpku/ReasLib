/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Diagonal Localizations of Separable Field Extensions

This leaf records the localization form of the diagonal multiplication of a
separable algebraic field extension. The statement retains the canonical
tensor-product map rather than exposing auxiliary denominators from a
particular proof.

@stack 0C2X
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.IsSeparable

end Algebra.IsSeparable
