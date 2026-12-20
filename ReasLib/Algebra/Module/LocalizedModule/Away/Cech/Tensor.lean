/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Distributive.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor description of the extended alternating Cech complex

The module-valued extended alternating Cech complex is obtained by tensoring the ring-valued
complex with the module.  This file owns the explicit localization-product, Cech-conerve, and
degreewise comparisons used in that isomorphism.

@stack 0G6H
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits ComplexShape ModuleCat MonoidalCategory
open AlgebraicTopology LocalizedModule
open scoped TensorProduct

namespace LocalizedModule.Away.Cech.Alternating.Tensor

variable {R : Type u} [CommRing R]
variable {r : ℕ}
variable (f : Fin r → R)
variable (M : Type u) [AddCommGroup M] [Module R M]

/-- Termwise tensoring by `M` on cochain complexes. -/
@[stacks 0G6H "termwise tensor functor for Cech complexes"]
abbrev complexFunctor :
    CochainComplex (ModuleCat R) ℕ ⥤ CochainComplex (ModuleCat R) ℕ :=
  (tensorLeft (of R M)).mapHomologicalComplex (up ℕ)

/-- The ring-valued principal-localization family arrow. -/
@[stacks 0G6H "ring-valued principal-localization family arrow"]
abbrev ringArrow : Arrow (ModuleCat R) :=
  Arrow.mk (ModuleCat.ofHom (LocalizedModule.Away.Cech.familyMap R f))

/-- The module-valued principal-localization family arrow. -/
@[stacks 0G6H "module-valued principal-localization family arrow"]
abbrev moduleArrow : Arrow (ModuleCat R) :=
  Arrow.mk (ofHom (LocalizedModule.Away.Cech.familyMap M f))

/-- The ring-valued localization-family arrow after tensoring by `M`. -/
@[stacks 0G6H "tensor of the ring-valued localization-family arrow"]
abbrev tensorRingArrow : Arrow (ModuleCat R) :=
  (tensorLeft (of R M)).mapArrow.obj (ringArrow f)

/-- Termwise tensoring by `M` on cosimplicial modules. -/
@[stacks 0G6H "termwise tensor functor for cosimplicial modules"]
abbrev cosimplicialFunctor :
    CosimplicialObject (ModuleCat R) ⥤ CosimplicialObject (ModuleCat R) :=
  (CosimplicialObject.whiskering (ModuleCat R) (ModuleCat R)).obj (tensorLeft (of R M))

/-- Tensoring `M` with the product of the ring localizations is explicitly equivalent to the
product of the localized modules. -/
@[stacks 0G6H "tensor comparison for a principal-localization product"]
noncomputable def codomainLinearEquiv :
    M ⊗[R] (∀ i : Fin r, Localization.Away (f i)) ≃ₗ[R]
      ∀ i : Fin r, LocalizedModule.Away (f i) M :=
  (TensorProduct.piRight R R M (fun i : Fin r ↦ Localization.Away (f i))) ≪≫ₗ
    LinearEquiv.piCongrRight fun i : Fin r ↦
      TensorProduct.comm R M (Localization.Away (f i)) ≪≫ₗ
        (LocalizedModule.equivTensorProduct (Submonoid.powers (f i)) M).symm.restrictScalars R

/-- At each simplex, tensoring commutes with the wide pushout defining the Cech conerve. -/
@[stacks 0G6H "simplexwise tensor comparison for the Cech conerve"]
noncomputable def conerveComponent (n : SimplexCategory) :
    (((tensorLeft (of R M)).mapArrow.obj (ringArrow f)).cechConerve).obj n ≅
      ((cosimplicialFunctor M).obj ((ringArrow f).cechConerve)).obj n :=
  (HasColimit.isoOfNatIso
      (WidePushoutShape.diagramIsoWideSpan
        ((WidePushoutShape.wideSpan (ringArrow f).left
          (fun _ : Fin (n.len + 1) ↦ (ringArrow f).right)
          fun _ ↦ (ringArrow f).hom) ⋙ tensorLeft (of R M)))).symm ≪≫
    (preservesColimitIso (tensorLeft (of R M))
      (WidePushoutShape.wideSpan (ringArrow f).left
        (fun _ : Fin (n.len + 1) ↦ (ringArrow f).right)
        fun _ ↦ (ringArrow f).hom)).symm

end LocalizedModule.Away.Cech.Alternating.Tensor
