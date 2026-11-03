/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.HopkinsLevitzki
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic
public import Mathlib.RingTheory.Length

/-!
# Length on the finite-module Grothendieck group

Over an Artinian ring, composition length is additive in short exact sequences and therefore
descends to a homomorphism `K'_0(R) → ℤ`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CategoryTheory.ModuleCat.K0

variable (R : Type u) [Ring R]

/-
API design: `finite`, `finiteOf`, and `finiteClass` already own the carrier and its generators,
so the length map stays in `ModuleCat.K0` with a short leaf name.  The generator functional is
concrete; only the relation-kernel proof is deferred.  Both bundled and unbundled evaluation
theorems are public so downstream code never unfolds the quotient lift or installs an auxiliary
`FGModuleCat` object by hand.
-/

end CategoryTheory.ModuleCat.K0
