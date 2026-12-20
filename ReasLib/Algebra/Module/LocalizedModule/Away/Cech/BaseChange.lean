/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for extended alternating Cech complexes

The principal-localization family, its Cech conerve, and the extended alternating complex all
commute with extension of scalars.  The module-valued result is assembled from the ring-valued
comparison, the tensor description, and the tensor/extension reassociation.

@stack 0G6I
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits ComplexShape ModuleCat MonoidalCategory
open AlgebraicTopology LocalizedModule
open scoped TensorProduct

namespace LocalizedModule.Away.Cech.Alternating.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {r : ℕ}

-- Local instance justification (instance diamond): the target-side tensor action is needed only
-- while normalizing extension of scalars, and exporting it would compete with the left action.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Extension of scalars on modules. -/
@[stacks 0G6I "scalar-extension functor for Cech base change"]
abbrev functor : ModuleCat R ⥤ ModuleCat S :=
  ModuleCat.extendScalars (algebraMap R S)

/-- Extension of scalars applied termwise to cochain complexes. -/
@[stacks 0G6I "termwise scalar extension for Cech complexes"]
abbrev complexFunctor :
    CochainComplex (ModuleCat R) ℕ ⥤ CochainComplex (ModuleCat S) ℕ :=
  (functor (R := R) (S := S)).mapHomologicalComplex (up ℕ)

/-- The image in `S` of a finite family in `R`. -/
@[stacks 0G6I "base-changed principal-localization family"]
abbrev imageFamily (f : Fin r → R) : Fin r → S :=
  fun i ↦ algebraMap R S (f i)

/-- The ring-valued principal-localization family arrow over `R`. -/
@[stacks 0G6I "source principal-localization family arrow"]
abbrev ringArrow (f : Fin r → R) : Arrow (ModuleCat R) :=
  Arrow.mk (ModuleCat.ofHom (LocalizedModule.Away.Cech.familyMap R f))

/-- The ring-valued family arrow after extension of scalars to `S`. -/
@[stacks 0G6I "scalar extension of the principal-localization family arrow"]
abbrev extendedRingArrow (f : Fin r → R) : Arrow (ModuleCat S) :=
  (functor (R := R) (S := S)).mapArrow.obj (ringArrow f)

/-- The principal-localization family arrow of the image family over `S`. -/
@[stacks 0G6I "target principal-localization family arrow"]
abbrev imageRingArrow (f : Fin r → R) : Arrow (ModuleCat S) :=
  Arrow.mk (ModuleCat.ofHom (LocalizedModule.Away.Cech.familyMap S (imageFamily f)))

/-- Extension of scalars applied termwise to cosimplicial modules. -/
@[stacks 0G6I "termwise scalar extension for cosimplicial modules"]
abbrev cosimplicialFunctor :
    CosimplicialObject (ModuleCat R) ⥤ CosimplicialObject (ModuleCat S) :=
  (CosimplicialObject.whiskering (ModuleCat R) (ModuleCat S)).obj
    (functor (R := R) (S := S))

/-- Extending the regular `R`-module to `S` gives the regular `S`-module. -/
@[stacks 0G6I "base change of the regular module"]
noncomputable def ringIso :
    (functor (R := R) (S := S)).obj (ModuleCat.of R R) ≅ ModuleCat.of S S :=
  ModuleCat.ExtendScalars.tensorIso (R := R) (S := S) (ModuleCat.of R R) ≪≫
    (Algebra.TensorProduct.rid R S S).toLinearEquiv.toModuleIso

/-- Extension of scalars commutes explicitly with the finite product of principal
localizations. -/
@[stacks 0G6I "base change of a finite principal-localization product"]
noncomputable def familyLinearEquiv (f : Fin r → R) :
    S ⊗[R] (∀ i : Fin r, Localization.Away (f i)) ≃ₗ[S]
      ∀ i : Fin r, Localization.Away (algebraMap R S (f i)) :=
  TensorProduct.piRight R S S (fun i : Fin r ↦ Localization.Away (f i)) ≪≫ₗ
    LinearEquiv.piCongrRight fun i : Fin r ↦
      (IsLocalization.Away.tensorEquiv S (f i) (Localization.Away (f i))).toLinearEquiv

/-- The scalar extension of the product of principal localizations is the product attached to
the image family. -/
@[stacks 0G6I "bundled base change of a principal-localization product"]
noncomputable def familyIso (f : Fin r → R) :
    (functor (R := R) (S := S)).obj
        (ModuleCat.of R (∀ i : Fin r, Localization.Away (f i))) ≅
      ModuleCat.of S (∀ i : Fin r, Localization.Away (algebraMap R S (f i))) :=
  ModuleCat.ExtendScalars.tensorIso (R := R) (S := S)
      (ModuleCat.of R (∀ i : Fin r, Localization.Away (f i))) ≪≫
    (familyLinearEquiv f).toModuleIso

/-- At each simplex, extension of scalars commutes with the wide pushout defining the Cech
conerve. -/
@[stacks 0G6I "simplexwise base change of the Cech conerve"]
noncomputable def conerveComponent (f : Fin r → R) (n : SimplexCategory) :
    (extendedRingArrow (R := R) (S := S) f).cechConerve.obj n ≅
      ((cosimplicialFunctor (R := R) (S := S)).obj
        ((ringArrow (R := R) f).cechConerve)).obj n :=
  (HasColimit.isoOfNatIso
      (WidePushoutShape.diagramIsoWideSpan
        ((WidePushoutShape.wideSpan (ringArrow (R := R) f).left
          (fun _ : Fin (n.len + 1) ↦ (ringArrow (R := R) f).right)
          fun _ ↦ (ringArrow (R := R) f).hom) ⋙ functor (R := R) (S := S)))).symm ≪≫
    (preservesColimitIso (functor (R := R) (S := S))
      (WidePushoutShape.wideSpan (ringArrow (R := R) f).left
        (fun _ : Fin (n.len + 1) ↦ (ringArrow (R := R) f).right)
        fun _ ↦ (ringArrow (R := R) f).hom)).symm

/-- Tensoring after termwise scalar extension is the complex associated to the composite
module functor. -/
@[stacks 0G6I "tensor after termwise scalar extension"]
noncomputable def tensorExtendScalarsComplexIso
    (M : Type u) [AddCommGroup M] [Module R M]
    (K : CochainComplex (ModuleCat R) ℕ) :
    ((tensorLeft ((functor (R := R) (S := S)).obj (ModuleCat.of R M))).mapHomologicalComplex
        (up ℕ)).obj ((complexFunctor (R := R) (S := S)).obj K) ≅
      (((functor (R := R) (S := S)) ⋙
        tensorLeft ((functor (R := R) (S := S)).obj (ModuleCat.of R M))).mapHomologicalComplex
          (up ℕ)).obj K :=
  eqToIso rfl

/-- Extending the tensor-by-`M` complex is the complex associated to the composite module
functor. -/
@[stacks 0G6I "scalar extension of a tensor complex"]
noncomputable def extendScalarsTensorComplexIso
    (M : Type u) [AddCommGroup M] [Module R M]
    (K : CochainComplex (ModuleCat R) ℕ) :
    ((tensorLeft (ModuleCat.of R M) ⋙ functor (R := R) (S := S)).mapHomologicalComplex
        (up ℕ)).obj K ≅
      (complexFunctor (R := R) (S := S)).obj
        (((tensorLeft (ModuleCat.of R M)).mapHomologicalComplex (up ℕ)).obj K) :=
  eqToIso rfl

/-- Rebracketing comparison between tensoring an extended complex by `S ⊗[R] M` and extending
the tensor-by-`M` complex. -/
@[stacks 0G6I "tensor and scalar-extension reassociation for Cech complexes"]
noncomputable def tensorReassociationIso
    (M : Type u) [AddCommGroup M] [Module R M]
    (K : CochainComplex (ModuleCat R) ℕ) :
    ((tensorLeft (ModuleCat.of S (S ⊗[R] M))).mapHomologicalComplex (up ℕ)).obj
        ((complexFunctor (R := R) (S := S)).obj K) ≅
      (complexFunctor (R := R) (S := S)).obj
        (((tensorLeft (ModuleCat.of R M)).mapHomologicalComplex (up ℕ)).obj K) :=
  let extendedM := (functor (R := R) (S := S)).obj (ModuleCat.of R M)
  let tensorLeftModuleIso : tensorLeft extendedM ≅ tensorLeft (ModuleCat.of S (S ⊗[R] M)) :=
    (tensoringLeft (ModuleCat S)).mapIso
      (ModuleCat.ExtendScalars.tensorIso (R := R) (S := S) (ModuleCat.of R M))
  let tensorCommIso :
      tensorLeft (ModuleCat.of R M) ⋙ functor (R := R) (S := S) ≅
        functor (R := R) (S := S) ⋙ tensorLeft extendedM :=
    ModuleCat.ExtendScalars.tensorLeftIso (algebraMap R S) (ModuleCat.of R M)
  let tensorCommComplexIso :
      (((functor (R := R) (S := S)) ⋙ tensorLeft extendedM).mapHomologicalComplex
          (up ℕ)).obj K ≅
        ((tensorLeft (ModuleCat.of R M) ⋙ functor (R := R) (S := S)).mapHomologicalComplex
          (up ℕ)).obj K :=
    ((NatIso.mapHomologicalComplex tensorCommIso (up ℕ)).app K).symm
  ((NatIso.mapHomologicalComplex tensorLeftModuleIso (up ℕ)).app
      ((complexFunctor (R := R) (S := S)).obj K)).symm ≪≫
    tensorExtendScalarsComplexIso M K ≪≫
    tensorCommComplexIso ≪≫
    extendScalarsTensorComplexIso M K

end LocalizedModule.Away.Cech.Alternating.BaseChange
