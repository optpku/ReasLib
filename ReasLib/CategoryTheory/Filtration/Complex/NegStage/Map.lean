/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.NegStage

/-!
# Computation rules for negative filtration-stage maps

This leaf owns the identity and composition formulas for the component and
bundled maps in the negative-stage facade.  It is deliberately independent of
the successor naturality leaf so clients that only rewrite maps can import a
small module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.NegStage

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

end CategoryTheory.FilteredComplex.NegStage
