/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Completion
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.TorsionComplete
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local cohomology and canonical derived Hom

For a finitely generated ideal, this file compares canonical derived Hom between derived
completions with canonical derived Hom between the corresponding local-cohomology objects.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

open Completion InternalHom

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
