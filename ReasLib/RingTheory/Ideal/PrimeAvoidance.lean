/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime avoidance

This module re-exports Mathlib's ideal operations and quotient ring definitions,
along with attributes for external cross-references. The ideal operations import
includes finite prime avoidance: if an ideal is contained in a finite union of
ideals, all but at most two of which are prime, then one of them contains it.

## References

Mathlib's prime avoidance lemma cites the following textbooks.

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 1.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Chapter 3.
-/

@[expose] public section

universe u v

open scoped Pointwise

namespace Ideal

end Ideal
