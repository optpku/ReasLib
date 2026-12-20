/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.Countable
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
public import ReasLib.CategoryTheory.Limits.CoproductToProduct
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Coproducts and Products of Shifted Families

For a `ℤ`-indexed family `M`, this module names the family `M n[-n]` in a derived category and its
canonical coproduct-to-product comparison. Exact countable coproducts and products make that
comparison invertible; the Grothendieck case is a specialization of this neutral statement.
-/

open CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.ShiftedFamily

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The derived family whose `n`-th object is `M n` placed in cohomological degree `n`. -/
@[stacks 07DA "shifted family"]
abbrev objects (M : ℤ → A) (n : ℤ) : DerivedCategory A :=
  (DerivedCategory.singleFunctor A n).obj (M n)

/-- The canonical map from the coproduct of `M n[-n]` to the product of the same family. -/
@[stacks 07DA "coproduct-to-product comparison"]
def comparison (M : ℤ → A)
    [HasCoproduct (objects M)] [HasProduct (objects M)] :
    (∐ objects M) ⟶ ∏ᶜ objects M :=
  coproductToProduct (objects M)

end CategoryTheory.DerivedCategory.ShiftedFamily
