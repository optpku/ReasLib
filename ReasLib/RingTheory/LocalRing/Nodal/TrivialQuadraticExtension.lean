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
# Quadratic algebras and normalization of nodal local rings

This module re-exports the definition of a nodal local ring and the construction
of its quadratic algebra over the residue field. It also re-exports the
normalization interface for nodal local rings, with material on branches and
residue fields.
-/

@[expose] public section

noncomputable section

open IsLocalRing Polynomial

universe u v w

namespace NodalLocalRing

end NodalLocalRing
