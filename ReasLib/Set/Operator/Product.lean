/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Set.Graph

/-!
# Products of set-valued operators

`SetValuedOperator.prod` sends an input pair to the Cartesian product of the
two value sets. An output pair belongs to this product exactly when each
component belongs to the value set at the corresponding input component.
The `SetValuedOperator` scope provides the infix notation `×` for this operation.
-/

@[expose] public section

universe u v w z

namespace SetValuedOperator

variable {X : Type u} {Y : Type v}
variable {Z : Type w} {W : Type z}

/-- The product of two set-valued operators acts componentwise on pairs of inputs. -/
def prod (A : SetValuedOperator X Y) (B : SetValuedOperator Z W) :
    SetValuedOperator (X × Z) (Y × W) :=
  fun p ↦ A p.1 ×ˢ B p.2

scoped[SetValuedOperator] infixr:35 " × " => SetValuedOperator.prod

/-- Membership in the product operator is equivalent to componentwise membership. -/
@[simp] theorem mem_prod_iff
    (A : SetValuedOperator X Y) (B : SetValuedOperator Z W)
    (p : X × Z) (u : Y × W) :
    u ∈ (A × B) p ↔ u.1 ∈ A p.1 ∧ u.2 ∈ B p.2 := Iff.rfl

end SetValuedOperator
