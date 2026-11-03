/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank.Domain
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Grothendieck Rank over a Principal Ideal Domain

Over a principal ideal domain, every finite-module Grothendieck class is its
generic rank times `[R]`. This supplies explicit inverse maps and identifies
both `K₀(R)` and `K'_0(R)` with `ℤ`.

@stack 0FJ8
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat.K0

-- Split off one coordinate to compute the class of a standard finite free module.

-- A finite basis transports the standard calculation to any finite free module.

end CategoryTheory.ModuleCat.K0

namespace CategoryTheory.ModuleCat.K0.Finite

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

end CategoryTheory.ModuleCat.K0.Finite

namespace CategoryTheory.ModuleCat.K0.Projective

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

end CategoryTheory.ModuleCat.K0.Projective

namespace CategoryTheory.ModuleCat.K0

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

end CategoryTheory.ModuleCat.K0
