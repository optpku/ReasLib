/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.HomDiagram
public import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect complexes over filtered colimits

This leaf owns the explicit stage and Hom-diagram data used for filtered-colimit descent of
perfect derived modules. The maps and comparison isomorphisms are concrete; the descent and
filtered-colimit assertions are proposition-valued statements.

@stack 0BC7
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.DerivedCategory.Perfect.FilteredColimit

variable {I : Type v} [Preorder I] [IsFiltered I]
variable (F : I ⥤ CommRingCat.{u}) [HasColimit F]

/-- The ring underlying the categorical filtered colimit of `. -/
@[stacks 0BC7 "filtered colimit ring"]
abbrev ringColimit : Type u := (colimit F : CommRingCat.{u})

section Hom

variable (i₀ : I)

end Hom

end CategoryTheory.DerivedCategory.Perfect.FilteredColimit
