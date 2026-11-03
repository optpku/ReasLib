/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.RegularLocalRing.Parameters.Dimension

@[expose] public section

/-!
# Derived Properties of Systems of Parameters

This module collects regular-sequence and quotient-regularity consequences of the chosen-family
parameter API.  The definitions themselves remain in `Parameters` so clients that only construct
parameter families do not import the regular-sequence development.
-/

universe u

namespace IsLocalRing

namespace IsRegularSystemOfParameters

end IsRegularSystemOfParameters

namespace IsPartOfRegularSystemOfParameters

end IsPartOfRegularSystemOfParameters

end IsLocalRing

namespace IsRegularLocalRing

end IsRegularLocalRing

universe v

namespace RingHom

end RingHom
