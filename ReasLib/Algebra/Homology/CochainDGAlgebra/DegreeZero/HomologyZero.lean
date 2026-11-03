/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.CochainDGAlgebra.HomologyZero
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zeroth cohomology of an ordinary algebra model

The degree-zero DGA model of an ordinary algebra is a useful boundary between the ordinary and
DG APIs.  This leaf owns the algebra equivalence on zeroth cohomology explicitly, so downstream
Morita statements can transport their prescribed endomorphism algebra without inspecting the
single-term complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CochainDGAlgebra

variable (R : Type u) [CommRing R]
variable (A : Type v) [Ring A] [Algebra R A]

end CochainDGAlgebra
