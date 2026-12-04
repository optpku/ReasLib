/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Nodal
public import ReasLib.RingTheory.LocalRing.Branches
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normalization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Normalization and branches of nodal local rings

This module re-exports the theory of nodal local rings and their quadratic residue-field
algebras, along with branch counts defined using henselization and strict henselization.
It also exports material on residue fields, Nagata finiteness, and the quotient of the
normalization by the image of the original ring.
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v w

namespace IsLocalRing

end IsLocalRing

namespace Normalization

end Normalization
