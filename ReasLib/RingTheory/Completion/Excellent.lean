/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Frobenius.Subfield
public import ReasLib.RingTheory.Excellent

/-!
# Adic completion and excellent rings

This module re-exports adic completion as an algebra, along with regular local rings, their
residue fields, and étale algebras. It also exposes the definitions of quasi-excellence and
excellence and the Frobenius subfield of `p`-th powers in characteristic `p`.
-/

@[expose] public section

universe u

open IsLocalRing
open FieldExtension.Frobenius

namespace IsRegularLocalRing

end IsRegularLocalRing
