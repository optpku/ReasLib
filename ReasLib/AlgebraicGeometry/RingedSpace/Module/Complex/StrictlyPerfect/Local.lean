/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Locally strictly perfect complexes on ringed spaces

The canonical owner is an `ObjectProperty` on cochain complexes of `𝒪_X`-modules.  Its
source-facing API exposes the witnessing open cover; comparisons with other presentations live
in separate bridge leaves.
-/

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

/-- Example 20.50.2: complexes that become strictly perfect after restriction to every member
of one open cover of the ringed space. -/
@[stacks 0FP9 "object property"]
def locallyStrictlyPerfect :
    ObjectProperty (_root_.CochainComplex (Modules X) ℤ) :=
  fun E ↦ ∃ (ι : Type u) (U : ι → Opens X),
    IsOpenCover U ∧
      ∀ i : ι,
        _root_.SheafOfModules.CochainComplex.IsStrictlyPerfect
          (restrictedComplexOnOpen X (U i) E)

/-- Example 20.50.2: membership in the locally strictly perfect object property. -/
@[stacks 0FP9 "predicate"]
abbrev IsLocallyStrictlyPerfect
    (E : _root_.CochainComplex (Modules X) ℤ) : Prop :=
  locallyStrictlyPerfect E

/-- Locally strictly perfect complexes, as a full subcategory. -/
abbrev LocallyStrictlyPerfect :=
  (locallyStrictlyPerfect (X := X)).FullSubcategory

namespace LocallyStrictlyPerfect

/-- The canonical inclusion of locally strictly perfect complexes. -/
abbrev ι : LocallyStrictlyPerfect (X := X) ⥤
    _root_.CochainComplex (Modules X) ℤ :=
  ObjectProperty.ι _

end LocallyStrictlyPerfect

end AlgebraicGeometry.RingedSpace.CochainComplex
