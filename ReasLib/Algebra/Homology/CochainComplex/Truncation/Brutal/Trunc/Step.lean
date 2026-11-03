/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Successive brutal truncations

This leaf owns the quotient piece and short exact row between two consecutive stages of the
canonical brutal truncation tower.  It is independent of derived categories and Postnikov
systems.
-/

@[expose] public section

open CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Piece

/-- The single complex supported at the cutoff of the `n`th brutal truncation. -/
@[stacks 0D8Z "single piece of a brutal truncation"]
noncomputable abbrev obj (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) (Brutal.Tower.index n)).obj
    (K.X (Brutal.Tower.index n))

/-- The map of cutoff pieces induced by a cochain map. -/
noncomputable abbrev map {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℕ) :
    obj K n ⟶ obj L n :=
  (HomologicalComplex.single A (ComplexShape.up ℤ) (Brutal.Tower.index n)).map
    (f.f (Brutal.Tower.index n))

end Piece

namespace Step

end Step

end CategoryTheory.CochainComplex.Brutal.Trunc
