/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Over

/-!
# Square-zero extensions of schemes

A locally surjective square-zero extension of a scheme's structure sheaf with quasi-coherent
kernel determines a scheme and a first-order thickening. Conversely, a first-order thickening
is recovered from its inverse-image presentation sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SquareZeroExtension

variable {S X : Scheme.{u}} [X.Over S]
variable (A : TopCat.Sheaf CommRingCat.{u} X.toTopCat)
variable (π : A ⟶ X.sheaf)
variable [hπsurj : CategoryTheory.Sheaf.IsLocallySurjective π]
variable (hπ : KernelIdeal.IsSquareZero π)

/-- The inverse image of the structure sheaf of the base along the structure morphism of `X`. -/
abbrev baseSheaf (S X : Scheme.{u}) [X.Over S] :
    TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (X ↘ S).base).obj S.sheaf

/-- The canonical projection from the inverse image of the base structure sheaf to `X.sheaf`. -/
def baseProjection (S X : Scheme.{u}) [X.Over S] : baseSheaf S X ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm (X ↘ S).toShHom

variable (α : baseSheaf S X ⟶ A)
variable (hα : α ≫ π = baseProjection S X)

end AlgebraicGeometry.Scheme.SquareZeroExtension

namespace AlgebraicGeometry.IsFirstOrderThickening

variable {S X X' : Scheme.{u}}
variable (i : X ⟶ X') [hi : IsFirstOrderThickening i]

/-- The inverse-image presentation sheaf of a first-order thickening. -/
abbrev presentationSheaf : TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  (TopCat.Sheaf.pullback CommRingCat.{u} i.base).obj X'.sheaf

/-- The canonical projection from the inverse-image presentation sheaf to `X.sheaf`. -/
def presentationProjection : presentationSheaf i ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom

/-- Square-zero support gives surjectivity of the supplied closed immersion. -/
theorem presentation_surjective : Function.Surjective i := by
  letI : IsClosedImmersion i := hi.toIsFiniteOrderThickening.isClosedImmersion
  have hsupport : i.ker.support = ⊤ := by
    rw [← Scheme.IdealSheafData.support_pow_succ i.ker 1, hi.ker_pow_succ]
    exact Scheme.IdealSheafData.support_bot
  apply Set.range_eq_univ.mp
  rw [← i.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
  exact congrArg SetLike.coe hsupport

/-- The underlying homeomorphism uses the stored closed-immersion and square-zero
conditions, with the native ideal-support argument supplying its surjectivity. -/
def presentationHomeomorph : X ≃ₜ X' := by
  letI : IsClosedImmersion i := hi.toIsFiniteOrderThickening.isClosedImmersion
  exact (isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨i.isClosedEmbedding.isEmbedding, presentation_surjective i⟩).homeomorph

variable (S : Scheme.{u}) [X.Over S] [X'.Over S] [hOver : i.IsOver S]

end AlgebraicGeometry.IsFirstOrderThickening
