/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 016R

# Hom equivalences for indexed products and coproducts

This file packages the universal properties of indexed products and coproducts as Hom
equivalences. Binary products and coproducts are derived through the walking-pair specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits

namespace pairFunction

variable {C : Type u} [Category.{v} C]

/-- A chosen binary product supplies the same product viewed as a `WalkingPair`-indexed
family. -/
@[stacks 016R "binary products as walking-pair indexed products",
  stacks 0170 "binary products as walking-pair indexed products"]
instance hasProduct (X Y : C) [HasBinaryProduct X Y] :
    HasProduct (pairFunction X Y) :=
  inferInstanceAs (HasLimit (pair X Y))

/-- A chosen binary coproduct supplies the same coproduct viewed as a `WalkingPair`-indexed
family. -/
@[stacks 04AN "binary coproducts as walking-pair indexed coproducts"]
instance hasCoproduct (X Y : C) [HasBinaryCoproduct X Y] :
    HasCoproduct (pairFunction X Y) :=
  inferInstanceAs (HasColimit (pair X Y))

end pairFunction

namespace WalkingPair

namespace piEquiv

end piEquiv

end WalkingPair

namespace Pi

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} (X : ι → C) [HasProduct X]

namespace homEquiv

end homEquiv

end Pi

namespace Sigma

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} (X : ι → C) [HasCoproduct X]

namespace homEquiv

end homEquiv

end Sigma

namespace prod

variable {C : Type u} [Category.{v} C]
variable (X Y : C) [HasBinaryProduct X Y]

namespace homEquiv

end homEquiv

end prod

namespace coprod

variable {C : Type u} [Category.{v} C]
variable (X Y : C) [HasBinaryCoproduct X Y]

namespace homEquiv

end homEquiv

end coprod

end CategoryTheory.Limits
