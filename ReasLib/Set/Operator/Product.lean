module

public import ReasLib.Set.Graph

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
