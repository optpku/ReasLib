/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.CategoryTheory.Filtration.Complex.NegStage.Index

/-!
# Arithmetic API for the brutal tower index

The brutal tower reuses the neutral negative-stage index.  These facade
lemmas keep arithmetic in the `Brutal.Tower` namespace while retaining one
canonical owner for the underlying integer sequence.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.CochainComplex.Brutal.Tower

end CategoryTheory.CochainComplex.Brutal.Tower
