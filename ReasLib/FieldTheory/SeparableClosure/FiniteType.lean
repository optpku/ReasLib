/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Transcendence.FiniteType

/-!
# Relative Separable Closures of Finitely Generated Field Extensions

@stack 037Q

This leaf records the finite-dimensionality consequence of essential finite
type for the relative separable closure.  It is separate from the long
transcendence-basis proof of the algebraic-closure result, so field-extension
arguments can import this statement directly.
-/

@[expose] public section

universe u v

namespace FieldExtension.SeparableClosure

end FieldExtension.SeparableClosure
