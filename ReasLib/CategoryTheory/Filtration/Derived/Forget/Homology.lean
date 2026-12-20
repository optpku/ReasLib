/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Forget
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteHomology
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology after forgetting a finite filtration

This leaf compares homology after the direct homotopy-to-derived forgetful functor with the
homology functor already defined on finite filtered homotopy complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived.Forget.Homology

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- Homology after `Forget.homotopy` agrees with homology after forgetting the filtration at the
homotopy level. -/
@[stacks 05S3 "finite filtered forgetful homology comparison"]
noncomputable def factorIso (n : ℤ) :
    Forget.homotopy C ⋙ DerivedCategory.homologyFunctor C n ≅ Finite.Forget.homology C n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactorsh C n)

end CategoryTheory.FilteredObject.FiniteDerived.Forget.Homology
