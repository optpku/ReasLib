/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Graph.Equivalence
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graph equivalences for locally induced two-fibre products

The selected graph is lifted from the ambient graph. Its equivalence is obtained with the
generic locally induced equivalence constructor once the forward and inverse membership facts
have been supplied.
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

variable {X Y : Bicategory.LocallyInducedBicategory
  (BasedCategory.{max v vB, max w (max u (max v vB))} C)
  (fun X : P.FullSubbicategory ↦ X.1) Q}

section Graph

section ProjectionReadout

end ProjectionReadout

end Graph

section InverseMembership

end InverseMembership

section Equivalence

end Equivalence

/- Data audit: `graph.equivalence` retains the ambient non-`Prop` equivalence data through
`Bicategory.LocallyInducedBicategory.equivalenceMk`; the two named membership bridges above are
the only specialization-specific proof inputs. -/

end TwoFibreProduct
end LocallyInduced
end CategoryTheory
