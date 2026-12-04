/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Normalization.Basic
public import ReasLib.RingTheory.Normalization.OneDimensional
public import ReasLib.RingTheory.Normalization.OneDimensional.Henselization
public import ReasLib.RingTheory.Normalization.OneDimensional.Completion
public import ReasLib.RingTheory.Normalization.OneDimensional.BaseChange
public import ReasLib.RingTheory.Normalization.OneDimensional.DeltaInvariant
public import ReasLib.RingTheory.Normalization.OneDimensional.Branches
public import ReasLib.RingTheory.Normalization.BaseChange.Flat
public import ReasLib.RingTheory.Normalization.BaseChange.Henselian

/-!
# Normalization of commutative rings

This module reexports normalization as the integral closure of a ring in its total
quotient ring, together with the quotient by the image of the original ring and its
length, the delta invariant. The one-dimensional modules cover henselization,
completion, base change, and branch counts. Further imports cover normalization
under flat base change and in the henselian setting.
-/
