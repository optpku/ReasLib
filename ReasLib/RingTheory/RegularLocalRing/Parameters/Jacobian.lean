/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.RingTheory.RegularLocalRing.Parameters.Properties
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Jacobian criterion for partial regular systems of parameters

A unit determinant of absolute derivations makes the chosen maximal-ideal classes linearly
independent in the cotangent space.  The reusable core records the resulting partial regular
system of parameters; the two source-facing consequences retain the positive-length hypothesis.

@stack 0GEE
-/

@[expose] public section

universe u

open RingTheory Sequence

namespace IsLocalRing.IsPartOfRegularSystemOfParameters

end IsLocalRing.IsPartOfRegularSystemOfParameters

namespace IsRegularLocalRing

end IsRegularLocalRing
