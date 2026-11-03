/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GenericFlatness.Localization.Away
public import ReasLib.RingTheory.GenericFlatness.Locus
public import ReasLib.RingTheory.Spectrum.Prime.Localization.Away

/-!
# The generic-flatness locus under principal localization

The main theorem follows Mathlib's localization-locus convention: the inverse
image of the original locus along `Spec(R_f) → Spec(R)` is the locus of the
localized algebra-module pair.
-/

@[expose] public section

universe u v w

namespace GenericFlatness

/- API design for 051X: inverse image along `Spec(R_f) → Spec(R)` is the canonical functorial
statement.  Its homeomorphism/image companion is retained as source-facing glue for consumers
working inside the basic open `D(f)` rather than the localized spectrum. -/

end GenericFlatness
