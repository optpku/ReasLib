/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank
public import ReasLib.LinearAlgebra.Dimension.FractionRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic Rank over a Domain

Over a domain, `Module.finrank` is the generic rank: equivalently, it is the
dimension after base change to the fraction field. The construction only needs
a commutative domain; PID structure is reserved for the inverse and
equivalence API in `Rank.PID`.

@stack 0FJ8
-/

@[expose] public section

noncomputable section

open CategoryTheory
universe u v

namespace CategoryTheory.ModuleCat.K0.Finite

variable (R : Type u) [CommRing R] [IsDomain R]

end CategoryTheory.ModuleCat.K0.Finite

namespace CategoryTheory.ModuleCat.K0.Projective

variable (R : Type u) [CommRing R] [IsDomain R]

end CategoryTheory.ModuleCat.K0.Projective

namespace CategoryTheory.ModuleCat.K0.Finite

variable (R : Type u) [CommRing R] [IsDomain R]

end CategoryTheory.ModuleCat.K0.Finite
