/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Extension.Homotopy.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor.Computation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for finite filtered extension homotopy comparisons

The declarations here specialize the generic bounded-below homotopy computation API to an
extension.  They intentionally expose only proposition-valued rewrite bridges; the functor and
comparison data remain owned by `Homotopy.Basic`.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Finite.FilteredInjective.Extension.Homotopy

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]

end CategoryTheory.DecreasingFilteredObject.Finite.FilteredInjective.Extension.Homotopy
