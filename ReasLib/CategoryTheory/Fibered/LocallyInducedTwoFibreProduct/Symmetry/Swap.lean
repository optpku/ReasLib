/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Symmetry of locally induced two-fibre products

The selected swap lifts the ordinary pseudo-pullback symmetry. Membership is the only new
proof input; projection, comparison, and involutivity data retain their ambient owners.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced
namespace TwoFibreProduct

variable {P : ObjectProperty (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1)}
variable [Q.IsMultiplicative]

variable {X Y S : Bicategory.LocallyInducedBicategory
  (BasedCategory.{max v vB, max w (max u (max v vB))} C)
  (fun X : P.FullSubbicategory ↦ X.1) Q}

/- Proof strategy: use projection detection together with the strict ambient projection
formulas `BasedCategory.PseudoPullback.swap.fst` and
`BasedCategory.PseudoPullback.swap.snd`. -/

section ProjectionComparison

end ProjectionComparison

end TwoFibreProduct
end LocallyInduced
end CategoryTheory
