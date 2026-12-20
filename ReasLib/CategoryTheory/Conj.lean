/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Conj

/-!
# Conjugation in a commutative endomorphism monoid

If the endomorphism monoid of an object `A` is commutative, conjugation by any
automorphism of `A` fixes every endomorphism. In
`Iso.conj_apply_eq_self_of_commutative`, commutativity lets the endomorphism pass
through the automorphism so that the automorphism cancels with its inverse.
-/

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
