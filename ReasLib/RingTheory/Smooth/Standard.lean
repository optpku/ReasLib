/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Standard.BaseChange.Fin
public import ReasLib.RingTheory.Smooth.Standard.BaseChange.Selected
public import ReasLib.RingTheory.Smooth.Standard.Element.Fin
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected
public import ReasLib.RingTheory.Smooth.Standard.Equiv.Fin
public import ReasLib.RingTheory.Smooth.Standard.Equiv.Selected
public import ReasLib.RingTheory.Smooth.Standard.Localization.Fin
public import ReasLib.RingTheory.Smooth.Standard.Localization.Selected
public import ReasLib.RingTheory.Smooth.Standard.Locus
public import ReasLib.RingTheory.Smooth.Standard.Normalized
public import ReasLib.RingTheory.Smooth.Standard.Presentation.Fin
public import ReasLib.RingTheory.Smooth.Standard.Presentation.Selected
public import ReasLib.RingTheory.Smooth.Standard.Retraction

/-!
# Standard elements of a presentation

This is the stable public façade for standard-element presentation APIs.
Fixed-presentation data lives in `Standard.Presentation`, while the global
element predicates live in `Standard.Element`. Matrix, localization, locus,
base-change, normalized-presentation, and retraction results live in focused
sibling leaves. Clients that need one layer only can import that leaf directly.
-/

@[expose] public section
