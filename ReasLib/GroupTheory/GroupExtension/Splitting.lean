/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Splitting group extensions with free quotient

A group extension with free quotient splits. Choosing a lift of each free
generator along the quotient map and using the universal property of the free
group gives a homomorphic section. Under the resulting semidirect product
equivalence, the inclusion of the quotient factor agrees with the chosen
splitting.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

noncomputable section

universe u v w

open GroupExtension
public section

variable {N : Type u} {GStar : Type v} {F : Type w} [Group N] [Group GStar] [Group F]

/-- An extension with free quotient admits a bundled splitting of its quotient map. -/
theorem GroupExtension.exists_splitting_of_free_quotient
    (S : GroupExtension N GStar F) [IsFreeGroup F] :
    Nonempty S.Splitting := by
  let s : F →* GStar :=
    IsFreeGroup.lift fun a ↦ Function.surjInv S.rightHom_surjective (IsFreeGroup.of a)
  have hs : S.rightHom.comp s = MonoidHom.id F := by
    apply IsFreeGroup.ext_hom
    intro a
    simp [s, Function.surjInv_eq]
  exact ⟨⟨s, fun g ↦ DFunLike.congr_fun hs g⟩⟩

/-- A splitting of an extension with free quotient gives a homomorphic right inverse to its quotient map. -/
theorem GroupExtension.exists_rightInverse_rightHom_of_free_quotient
    (S : GroupExtension N GStar F) [IsFreeGroup F] :
    ∃ s : F →* GStar, S.rightHom.comp s = MonoidHom.id F := by
  obtain ⟨s⟩ := S.exists_splitting_of_free_quotient
  exact ⟨s, s.rightHom_comp_splitting⟩

namespace GroupExtension.Splitting

/-- The canonical semidirect-product equivalence maps the right-factor inclusion to the chosen splitting. -/
theorem semidirectProductMulEquiv_inr {S : GroupExtension N GStar F} (s : S.Splitting) (g : F) :
    s.semidirectProductMulEquiv (SemidirectProduct.inr g) = s g := by
  change S.inl 1 * s g = s g
  simp

end GroupExtension.Splitting

end
