/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableClosure
public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization.ResidueCoordinate
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict henselizations with a specified residue field

This module records existence of a strict henselization together with a
specified separable closure of the residue field and compatible henselization
data.
-/

@[expose] public section

open IsLocalRing

universe u

namespace IsStrictHenselizationOf

end IsStrictHenselizationOf
