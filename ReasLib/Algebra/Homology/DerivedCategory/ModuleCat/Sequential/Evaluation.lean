/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sequential.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived evaluation of sequential varying-ring modules

@stack 091D
@stack 091H

Evaluation on the bottom topology is exact.  Hence stage evaluation of varying-ring module
systems induces a canonical functor on unbounded derived categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite

noncomputable section

universe u

namespace CategoryTheory.SequentialInverseSystem

-- Local instance justification (defeq pin): all derived evaluations in this file use Mathlib's
-- standard localization model; no alternative derived-category instance is exported.
attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along the successor map, bundled with its exactness. -/
@[stacks 091D "exact successor restriction of scalars"]
noncomputable abbrev exactTransition
    (F : SequentialInverseSystem CommRingCat.{u}) (n : Nat) :
    ModuleCat.{u} ((ringSystemAsRingCat F).obj (op n)) ⥤ₑ
      ModuleCat.{u} ((ringSystemAsRingCat F).obj (op (n + 1))) :=
  ModuleCat.RestrictScalars.exact (F.stepMap n).hom

/-- Derived restriction of scalars along the successor map of a sequential ring system. -/
@[stacks 091D "derived successor restriction of scalars"]
noncomputable abbrev derivedTransition
    (F : SequentialInverseSystem CommRingCat.{u}) (n : Nat) :
    DerivedCategory
        (ModuleCat.{u} ((ringSystemAsRingCat F).obj (op n))) ⥤
      DerivedCategory
        (ModuleCat.{u} ((ringSystemAsRingCat F).obj (op (n + 1)))) :=
  (exactTransition F n).mapDerivedCategory

/-- Stage evaluation of a bottom-topology module system preserves finite limits. -/
@[stacks 091D "finite limits under stage evaluation"]
noncomputable instance evaluationPreservesFiniteLimits
    (F : SequentialInverseSystem CommRingCat.{u}) (n : Nat) :
    PreservesFiniteLimits (evaluation.{u, u} F n) :=
  SheafOfModules.Finite.evaluationPreservesFiniteLimits
    (R := bottomRingSheaf F) (op n)

end CategoryTheory.SequentialInverseSystem
