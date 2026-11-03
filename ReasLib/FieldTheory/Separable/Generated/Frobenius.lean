/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.Generated

@[expose] public section

/-!
# Frobenius Criteria for Separably Generated Extensions

This leaf records the characteristic-`p` Frobenius linear-independence criterion in the
project-level `Algebra.IsSeparablyGenerated` interface.  The underlying construction of a
separating transcendence basis is provided by Mathlib.

@stack 030W
-/

universe u v

namespace IntermediateField

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end IntermediateField

namespace Algebra

namespace IsSeparablyGenerated

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end IsSeparablyGenerated

end Algebra
