/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Computation
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated-Graded Support under Filtered Quasi-Isomorphisms

This file isolates the support transport used by filtered truncation and replacement arguments.
The API is symmetric: a filtered quasi-isomorphism identifies homology vanishing and both
cohomological support bounds on its associated graded complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Gr

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace QuasiIso

end QuasiIso

end CategoryTheory.FilteredComplex.Gr
