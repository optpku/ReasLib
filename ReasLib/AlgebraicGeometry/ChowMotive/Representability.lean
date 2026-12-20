/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Yoneda

/-!
# Tate degrees for corepresenting Chow groups

The lemma `chowTate_degree` rewrites the Chow degree `i + m` of an
object with Tate index `m` as the difference between the target index
`m` and the source index `-i`. This is the graded Hom degree for maps
from the Tate object of index `-i`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

noncomputable section

universe u

namespace ChowMotive

variable {k : Type u} [Field k]

/-- The degree identity identifying a Tate corepresenter with the Chow degree. -/
theorem chowTate_degree (i m : ℤ) : i + m = m - -i := by
  ring

end ChowMotive
