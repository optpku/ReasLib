/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.Triangulated
public import ReasLib.Algebra.Homology.HomologicalComplex.Admissible
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.TermwiseFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Admissible extensions of K-flat termwise-flat complexes

An admissible short exact sequence is split after forgetting the differential.  The split graded
sequence controls termwise flatness, while its associated distinguished triangle controls
K-flatness.  This file combines those two reusable closure mechanisms.
@stack 06Y2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex.KFlat.termwiseFlat

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

end HomologicalComplex.KFlat.termwiseFlat
