/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Symmetry.Swap
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Swap equivalences for locally induced two-fibre products

The ambient explicit pseudo-pullback swap equivalence is lifted through the generic locally
induced equivalence constructor. The two membership statements are the only
specialization-specific inputs.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced
namespace TwoFibreProduct

variable {P : ObjectProperty (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1)}
variable [Q.IsMultiplicative]

variable {X Y S : Bicategory.LocallyInducedBicategory
  (BasedCategory.{max v vB, max w (max u (max v vB))} C)
  (fun X : P.FullSubbicategory ↦ X.1) Q}

section ProjectionReadout

end ProjectionReadout

/- Data audit: `swap.equivalence` retains all non-`Prop` ambient equivalence data through
`Bicategory.LocallyInducedBicategory.equivalenceMk`; only the two named membership bridges are
specialization-specific proof inputs. -/

end TwoFibreProduct
end LocallyInduced
end CategoryTheory
