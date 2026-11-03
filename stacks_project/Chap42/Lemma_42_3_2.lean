/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module.Multiplicity
import StacksCheckRecall

@[expose] public section

open scoped BigOperators

universe u v

namespace Module.CohenMacaulay

/- Lemma 42.3.2 (1): if a Cohen–Macaulay module `M` has support dimension one and
`M / xM` has support dimension zero, its quotient length is the sum of the lengths of
`R / (x, q)` weighted by the lengths of `M` localized at the minimal support primes. -/

end Module.CohenMacaulay

namespace Ideal.Quotient

/- Lemma 42.3.2 (2): if `x` acts regularly on `R / I` and `R / I` has dimension one,
the length of `R / (x, I)` is the sum of the lengths of `R / (x, q)` weighted by the
lengths of `(R / I)` localized at the minimal primes over `I`. -/

end Ideal.Quotient
