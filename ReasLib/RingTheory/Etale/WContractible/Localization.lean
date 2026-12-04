/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Span
public import ReasLib.RingTheory.Etale.WContractible
public import ReasLib.RingTheory.Localization.Specializing

/-!
# W-contractible rings and specializing localizations

This module re-exports the definition of w-contractible rings, for which every
faithfully flat weakly étale map out of the ring admits a retraction. It also
re-exports localizations obtained by inverting the elements that become units in
the coordinate ring of a standard locally closed stratum of the prime spectrum,
along with finiteness definitions and ideal span operations.
-/

@[expose] public section

universe u

namespace IsWContractibleRing

end IsWContractibleRing
