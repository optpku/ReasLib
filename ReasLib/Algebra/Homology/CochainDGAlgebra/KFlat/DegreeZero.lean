/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Flat Degree-Zero Cochain Differential Graded Algebras

This leaf characterizes K-flatness of the cochain DGA canonically associated to an ordinary
algebra in terms of flatness of its underlying module over the ground ring.
-/

noncomputable section

universe u v

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

end CochainDGAlgebra
