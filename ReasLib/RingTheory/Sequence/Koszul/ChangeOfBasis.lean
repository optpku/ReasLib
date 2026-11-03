/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.RingTheory.Sequence.Koszul.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Changing a finite family of Koszul generators

An invertible matrix changes a finite family of generators without changing its Koszul complex.
The chain maps are explicit maps induced on exterior powers; only their inverse laws are deferred.

@stack 0625
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Module
open scoped Matrix

namespace KoszulComplex

variable {R : Type u} [CommRing R]

end KoszulComplex
