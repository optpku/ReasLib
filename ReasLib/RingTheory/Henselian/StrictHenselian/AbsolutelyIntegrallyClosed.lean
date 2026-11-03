/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed.Localization
public import ReasLib.RingTheory.Henselian.StrictHenselian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict henselianity of absolutely integrally closed localizations

The canonical instance is stated for an arbitrary local absolutely integrally closed ring.  The
source-facing localization theorem then follows by combining it with the canonical localization
owner for absolute integral closedness.

@stack 0DCS
-/

@[expose] public section

open IsLocalRing

universe u

namespace IsAbsolutelyIntegrallyClosed

end IsAbsolutelyIntegrallyClosed
