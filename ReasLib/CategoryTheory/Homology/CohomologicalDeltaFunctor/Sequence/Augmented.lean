/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Sequence
public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Augmented Low-Degree Exact Windows

The ordinary low-degree window begins at `F⁰(X₁)`. This leaf adjoins the
canonical zero morphism on the left, producing the standard seven-object
exact sequence beginning with the zero object.
-/

open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- The low-degree exact window augmented on the left by the zero object:
`0 ⟶ F⁰(X₁) ⟶ F⁰(X₂) ⟶ F⁰(X₃) ⟶ F¹(X₁) ⟶ F¹(X₂) ⟶ F¹(X₃)`. -/
@[stacks 010Q "augmented low-degree cohomological exact window"]
def augmentedWindow (F : CohomologicalDeltaFunctor A B)
    [HasZeroObject B]
    {S : ShortComplex A} (hS : S.ShortExact) : ComposableArrows B 6 :=
  (F.lowDegreeWindow hS).zeroPrecomp 1

variable [HasZeroObject B]

namespace augmentedWindow

end augmentedWindow

end CategoryTheory.CohomologicalDeltaFunctor
