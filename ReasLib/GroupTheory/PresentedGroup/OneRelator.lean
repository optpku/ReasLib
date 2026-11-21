module

public import Mathlib.GroupTheory.PresentedGroup
public import ReasLib.GroupTheory.FreeGroup.ExponentSum

public section

namespace PresentedGroup

/-- An automorphism `e` of the free group induces an equivalence between the
one-relator presentations with relators `r` and `e r`. -/
def relatorEquiv {X : Type*} (r : FreeGroup X) (e : MulAut (FreeGroup X)) :
    PresentedGroup (Set.singleton r) ≃* PresentedGroup (Set.singleton (e r)) :=
  QuotientGroup.congr _ _ e (by
    rw [Subgroup.map_normalClosure _ _ e.surjective]
    exact congrArg Subgroup.normalClosure Set.image_singleton)

/-- The equivalence induced by `e` sends the quotient class of a word `w` to the
quotient class of `e w`. -/
@[simp] theorem relatorEquiv_mk {X : Type*} (r : FreeGroup X)
    (e : MulAut (FreeGroup X)) (w : FreeGroup X) :
    relatorEquiv r e (PresentedGroup.mk (Set.singleton r) w) =
      PresentedGroup.mk (Set.singleton (e r)) (e w) := by
  unfold relatorEquiv
  exact QuotientGroup.congr_mk' _ _ e _ w

/-- A one-relator presentation on at least two generators is equivalent to one
on the same generator type whose relator has exponent sum zero in some generator. -/
theorem exists_equiv_exponentSum_eq_zero {X : Type*}
    (r : FreeGroup X) (hX : 2 ≤ Cardinal.mk X) :
    ∃ (r' : FreeGroup X) (_ : PresentedGroup (Set.singleton r) ≃*
      PresentedGroup (Set.singleton r')) (t : X), FreeGroup.exponentSum t r' = 0 := by
  obtain ⟨α, t, ht⟩ := FreeGroup.exists_automorphism_exponentSum_eq_zero r hX
  exact ⟨α r, relatorEquiv r α, t, ht⟩

end PresentedGroup
