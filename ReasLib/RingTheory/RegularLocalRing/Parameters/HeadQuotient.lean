/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Quotient.Head
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.RegularLocalRing.Parameters

@[expose] public section

/-!
# Head Quotients of Local Parameter Families

The underlying ideal and unbundled quotient tail are owned by
`Ideal.Quotient.Head`.  This leaf only records the local refinement that
packages the tail in the maximal ideal of the quotient ring, together with
the parameter-ideal consequences needed by regular-local applications.
-/

universe u

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

namespace HeadQuotient

end HeadQuotient

end IsLocalRing
