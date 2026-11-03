/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.Single
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Residue

@[expose] public section

/-!
# The periodic chain complex over the dual numbers

The `ℕ`-indexed chain complex here models the cohomological complex supported in nonpositive
degrees.  It reuses `HomologicalComplex.alternatingConst`, so parity, shape, and zero composites
are owned by the generic Mathlib construction.

@stack 0A5Q
@stack 0A5U
-/

noncomputable section

universe u

open CategoryTheory

namespace DualNumber.Periodic

variable (k : Type u) [CommRing k]

end DualNumber.Periodic
