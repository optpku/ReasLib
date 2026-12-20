/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below right derived functors on injective complexes

Let `F` be an additive functor between abelian categories, and suppose its source has
enough injectives. On a bounded-below complex of injectives, the canonical comparison
from applying `F` degreewise to applying its total right derived functor is an isomorphism
in the target derived category. This is the component of `F.rightDerivedFunctorPlusUnit`
at the image of the complex in the bounded-below homotopy category of the source.

## References

* The Stacks Project Authors, *The Stacks Project*, chapter "The Trace Formula",
  section "Derived categories".
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe vA vB uA uB

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [EnoughInjectives A]

/-- The unit of the bounded-below right-derived functor is invertible on injective complexes. -/
@[stacks 03T7]
theorem rightDerivedFunctorPlusUnit_isIso_on_injectives
    (X : HomotopyCategory.Plus (InjectiveObject A)) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj X)) := by
  infer_instance

end CategoryTheory.Functor

end
