/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.StrictHenselization.Composition
public import ReasLib.RingTheory.Henselian.StrictHenselization.Specified

@[expose] public section

/-!
# Specified Strict Henselizations over a Henselization

@stack 0BSL

The neutral composition theorem is independent of residue-field coordinates.
This leaf records the source-facing existence statement after a henselization
and a separable closure of the original residue field have both been fixed.
-/

open IsLocalRing

universe u

namespace IsStrictHenselizationOf

end IsStrictHenselizationOf
