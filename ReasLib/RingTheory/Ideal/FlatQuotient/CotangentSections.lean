/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Locus
public import ReasLib.RingTheory.Ideal.Cotangent.Sections
public import ReasLib.RingTheory.Ideal.FlatQuotient

/-!
# Flat quotients and sections of cotangent modules

This module re-exports the flat-quotient predicate for `M/JM` over `R/J` and
the locus of primes where a module is flat over a fixed base ring. It also
re-exports the map from an ideal `I` to sections of the sheaf associated to
`I/I²` on a spectrum, together with its kernel viewed as an ideal.
-/

@[expose] public section

open TopologicalSpace

universe u v

namespace Ideal.IsFlatQuotient

end Ideal.IsFlatQuotient
