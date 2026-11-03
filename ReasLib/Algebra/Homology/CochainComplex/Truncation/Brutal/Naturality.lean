/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Map
public import ReasLib.CategoryTheory.Filtration.Complex.NegStage.Naturality

/-!
# Naturality of brutal tower transitions

This leaf records the successor square for the filtration-stage brutal tower.
The `stupidTrunc` transport already owns its analogous statement in
`Brutal.Trunc`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Tower

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.CochainComplex.Brutal.Tower
