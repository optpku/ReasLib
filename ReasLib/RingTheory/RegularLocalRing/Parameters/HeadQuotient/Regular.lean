/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Quotient.Head
public import ReasLib.RingTheory.RegularLocalRing.Parameters.HeadQuotient
public import ReasLib.RingTheory.RegularLocalRing.Parameters.Properties

@[expose] public section

/-!
# Regular Head Quotients of Parameter Systems

This leaf records the regular-local consequences of quotienting a regular
system of parameters by its first entry.  The generic quotient construction
is owned by `Ideal.Quotient.Head`; the local maximal-ideal tail is owned by
`Parameters.HeadQuotient`, while regular-sequence and dimension APIs remain
in their separate leaves.
-/

universe u

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsRegularSystemOfParameters

end IsRegularSystemOfParameters

end IsLocalRing
