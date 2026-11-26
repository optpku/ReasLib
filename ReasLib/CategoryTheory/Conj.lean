module

public import Mathlib.CategoryTheory.Conj

public section

universe u v

namespace CategoryTheory.Iso

/-- If the endomorphism monoid of `A` is commutative, conjugation by any self-isomorphism
of `A` fixes every endomorphism of `A`. -/
theorem conj_apply_eq_self_of_commutative {C : Type u} [Category.{v} C] {A : C}
    [Std.Commutative ((· * ·) : End A → End A → End A)]
    (α : A ≅ A) (g : End A) : α.conj g = g := by
  rw [Iso.conj_apply]
  have hmul : End.of α.hom * g = g * End.of α.hom :=
    Std.Commutative.comm _ _
  have hcomm : g ≫ α.hom = α.hom ≫ g := by
    rw [End.mul_def, End.mul_def] at hmul
    exact hmul
  calc
    α.inv ≫ g ≫ α.hom = α.inv ≫ (α.hom ≫ g) := by rw [hcomm]
    _ = (α.inv ≫ α.hom) ≫ g := by rw [← Category.assoc]
    _ = g := by simp

end CategoryTheory.Iso
