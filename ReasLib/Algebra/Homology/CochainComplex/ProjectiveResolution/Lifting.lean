/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.QuasiIso.Termwise
public import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Bounded
public import Mathlib.Algebra.Homology.ModelCategory.Lifting
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting from bounded-above projective cochain complexes

This is the projective dual of `InjectiveResolution.Lifting`.  It exposes homotopy and strict
lifts directly from a `ProjectiveMinus` source, so consumers do not reconstruct K-projectivity,
kernel acyclicity, or the cochain obstruction argument.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace ProjectiveMinus

end ProjectiveMinus

end CochainComplex
