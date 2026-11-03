/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy-category characterization of K-projective complexes

This leaf is the projective dual of the K-injective zero-morphism characterization.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

universe v u

namespace CochainComplex.IsKProjective

variable {A : Type u} [Category.{v} A] [Abelian A]

end CochainComplex.IsKProjective
