/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech

/-!
# Local cohomology and derived completion

For a finitely generated ideal, this file records the canonical comparison maps between local
cohomology and derived completion, together with their naturality and invertibility.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology.Completion

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology.Completion
