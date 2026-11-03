/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated.Properties
public import ReasLib.FieldTheory.Transcendence.PurelyTranscendental

/-!
# Formal smoothness and separability of field extensions

This leaf owns the field-extension bridges between Stacks-project
separability, formal smoothness, and first cotangent homology.  It is
independent of the Chapter 10 proof route through finite-adjoin direct limits.

@stack 031Y
@stack 031Z
@stack 0320
@stack 0321
@stack 0322
-/

@[expose] public section

universe u v

namespace Algebra

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end Algebra

namespace Algebra.FormallySmooth.CharP

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] [CharP k p]

end Algebra.FormallySmooth.CharP
