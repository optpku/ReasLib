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
  apply End.ext
  rw [Iso.conj_apply_asHom]
  have hmul : End.of α.hom * g = g * End.of α.hom :=
    Std.Commutative.comm _ _
  have hcomm : g.asHom ≫ α.hom = α.hom ≫ g.asHom :=
    congrArg (fun f : End A => f.asHom) hmul
  calc
    α.inv ≫ g.asHom ≫ α.hom = α.inv ≫ (α.hom ≫ g.asHom) := by rw [hcomm]
    _ = (α.inv ≫ α.hom) ≫ g.asHom := by rw [← Category.assoc]
    _ = g.asHom := by rw [α.inv_hom_id, Category.id_comp]

end CategoryTheory.Iso
