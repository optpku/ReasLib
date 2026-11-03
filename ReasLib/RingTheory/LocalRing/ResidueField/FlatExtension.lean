/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat local extensions realizing residue-field extensions

This leaf owns the flat local-algebra producer attached to a field extension
of the residue field of a local ring.  Its conclusion retains the constructed
ring and all comparison data needed by downstream consumers.
-/

@[expose] public section

universe u v

namespace IsLocalRing.ResidueField

end IsLocalRing.ResidueField
