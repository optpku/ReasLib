/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Presentation

/-!
# Jacobi–Zariski maps of completed naive cotangent complexes

The scalar extension of `NL_{B/A}^∧`, the chain maps induced by
a composite presentation, and the five homology maps form a six-term exact sequence.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open Algebra.Extension
open Algebra.NaiveCotangent.Adic
open scoped TensorProduct

namespace Algebra.NaiveCotangent.Adic

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [IsNoetherianRing A]
variable [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
variable (I : Ideal A) [hB : Algebra.TopologicallyFiniteType I B]
  [Algebra.TopologicallyFiniteType I C]
variable {ι κ : Type u}

omit hB

/-- The map on free generators sending `dx_i` to the corresponding generator of
the composite presentation. -/
def toCompOnVars :
    (ι → B) →ₗ[B] ((κ ⊕ ι) → C) :=
  LinearMap.pi (Sum.elim (fun _ ↦ 0)
    (fun i ↦ (Algebra.linearMap B C).comp (LinearMap.proj i)))

/-- The map on free generators restricting composite differentials to the
`y`-variables. -/
def ofCompOnVars :
    ((κ ⊕ ι) → C) →ₗ[C] (κ → C) :=
  LinearMap.funLeft C C Sum.inl

/-- `toCompOnVars` is zero on `y`-coordinates and applies `algebraMap B C` on
`x`-coordinates. -/
theorem toCompOnVars_apply (dx : ι → B) (x : κ ⊕ ι) :
    toCompOnVars dx x =
      Sum.elim (fun _ ↦ (0 : C)) (fun i ↦ algebraMap B C (dx i)) x := by
  cases x <;> rfl

/-- `ofCompOnVars` is precomposition with `Sum.inl`. -/
theorem ofCompOnVars_apply (dy : (κ ⊕ ι) → C) (j : κ) :
    ofCompOnVars dy j = dy (Sum.inl j) := rfl

variable [Fintype ι] [Fintype κ]

/-- Retraction to the old differential coordinates, using the explicit finite-product
tensor equivalence. -/
def toCompOnVarsRetraction :
    ((κ ⊕ ι) → C) →ₗ[C] C ⊗[B] (ι → B) := by
  classical
  exact (TensorProduct.piScalarRight B C C ι).symm.toLinearMap.comp
    (LinearMap.funLeft C C Sum.inr)

omit [Fintype κ] in
/-- Retraction after inclusion recovers the scalar-extended old generators. -/
theorem toCompOnVarsRetraction_liftBaseChange (w : C ⊗[B] (ι → B)) :
    toCompOnVarsRetraction
      (((toCompOnVars (κ := κ) (ι := ι)).liftBaseChange C) w) = w := by
  classical
  apply (TensorProduct.piScalarRight B C C ι).injective
  change (TensorProduct.piScalarRight B C C ι)
    ((TensorProduct.piScalarRight B C C ι).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  induction w using TensorProduct.inductionOn with
  | tmul c v =>
      ext i
      simp [LinearMap.liftBaseChange_tmul, toCompOnVars_apply, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
      ext i
      simp [map_add, ← hx, ← hy]

variable (P : Presentation A B I ι)
variable (Q : Presentation B C (I.map (algebraMap A B)) κ)

/-- The scalar extension `NL_{B/A}^∧ ⊗_B C` of a completed naive cotangent
complex. -/
def tensorComplex :
    ChainComplex (ModuleCat C) ℕ :=
  ((ModuleCat.extendScalars (algebraMap B C)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
    (naiveCotangent I P)

/-- The differential of `NL_{B/A}^∧ ⊗_B C` in degrees `1 → 0` is the scalar
extension of the Jacobian of `P`. -/
theorem tensorComplex_d_one_zero :
    (tensorComplex I P).d 1 0 =
      (ModuleCat.extendScalars (algebraMap B C)).map ((naiveCotangent I P).d 1 0) := rfl

/-- The quotient map `⊕ᵢ B dx_i ⟶ H^0(NL_{B/A}^∧)`. -/
def homologyZeroπ :
    ((naiveCotangent I P).X 0 : Type u) →ₗ[B]
      ((naiveCotangent I P).homology 0 : Type u) :=
  ((naiveCotangent I P).pOpcycles 0 ≫ (naiveCotangent I P).isoHomologyι₀.inv).hom

/-- The conormal map from a composite presentation to the relative presentation is surjective. -/
theorem ofCompCotangentMap_surjective :
    Function.Surjective (Cotangent.map (Presentation.ofCompHom Q P)) := by
  intro x
  obtain ⟨⟨g, hg⟩, rfl⟩ := Cotangent.mk_surjective x
  obtain ⟨f, hf⟩ := Presentation.ofComp_surjective Q P g
  have hker : f ∈ (Q.comp P).toExtension.ker := by
    change (Q.comp P).toAlgHom f = 0
    rw [← Presentation.ofCompHom_over Q P, hf]
    exact hg
  refine ⟨Cotangent.mk ⟨f, hker⟩, ?_⟩
  rw [Cotangent.map_mk]
  congr 1
  exact Subtype.ext hf

/-- After scalar extension, inclusion of the old free differential generators is injective. -/
theorem toCompOnVars_liftBaseChange_injective :
    Function.Injective ((toCompOnVars (B := B) (C := C) (κ := κ) (ι := ι)).liftBaseChange C) := by
  exact Function.LeftInverse.injective toCompOnVarsRetraction_liftBaseChange

omit [IsNoetherianRing A] [Algebra A C] [IsScalarTower A B C] [TopologicallyFiniteType I C] in
/-- There are no incoming boundaries in degree one of the two-term complex. -/
private theorem homologyOneToCotangent_condition :
    LinearMap.range ((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).moduleCatToCycles ≤
      LinearMap.ker
        (LinearMap.ker ((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).g.hom).subtype := by
  rintro _ ⟨x, rfl⟩
  have hf : ((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).f = 0 := by
    change (naiveCotangent (I.map (algebraMap A B)) Q).d _ 1 = 0
    rw [ChainComplex.prev]
    change (complex Q).d 2 1 = 0
    rw [complex, ChainComplex.mk'_d]
    exact CategoryTheory.Limits.comp_zero
  change ((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).f.hom x = 0
  rw [hf]
  rfl

/-- The degree-one homology class, viewed in the conormal module by descending
the inclusion of cycles through the zero boundary submodule. -/
private def homologyOneToCotangent :
    ((naiveCotangent (I.map (algebraMap A B)) Q).homology 1 : Type u) →ₗ[C]
      Q.toExtension.Cotangent :=
  (((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).moduleCatToCycles.range.liftQ
      (LinearMap.ker ((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).g.hom).subtype
      (homologyOneToCotangent_condition I Q)).comp
    ((naiveCotangent (I.map (algebraMap A B)) Q).sc 1).moduleCatHomologyIso.hom.hom

omit [IsNoetherianRing A] [Algebra A C] [IsScalarTower A B C] [TopologicallyFiniteType I C] in
/-- The explicit descent agrees with the inclusion of any representative cycle. -/
private theorem homologyOneToCotangent_homologyπ
    (x : (naiveCotangent (I.map (algebraMap A B)) Q).cycles 1) :
    homologyOneToCotangent I Q
        (((naiveCotangent (I.map (algebraMap A B)) Q).homologyπ 1).hom x) =
      ((naiveCotangent (I.map (algebraMap A B)) Q).iCycles 1).hom x := by
  let S := (naiveCotangent (I.map (algebraMap A B)) Q).sc 1
  have hπ := congrArg (fun f ↦ f.hom x) S.π_moduleCatCyclesIso_hom
  change S.moduleCatHomologyIso.hom.hom (S.homologyπ.hom x) =
    S.moduleCatLeftHomologyData.π.hom (S.moduleCatCyclesIso.hom.hom x) at hπ
  change (S.moduleCatToCycles.range.liftQ _ (homologyOneToCotangent_condition I Q))
    (S.moduleCatHomologyIso.hom.hom (S.homologyπ.hom x)) = S.iCycles.hom x
  rw [hπ]
  change (LinearMap.ker S.g.hom).subtype (S.moduleCatCyclesIso.hom.hom x) = _
  exact congrArg (fun f ↦ f.hom x) S.moduleCatCyclesIso_hom_i

/-- Lift a homology class to the composite conormal module, differentiate it,
retract to the old generators, and take the degree-zero homology class. -/
private def δValue
    (x : (naiveCotangent (I.map (algebraMap A B)) Q).homology 1) :
    C ⊗[B] ((naiveCotangent I P).homology 0 : Type u) :=
  (homologyZeroπ I P).baseChange C
    (toCompOnVarsRetraction
      (jacobian (Q.comp P)
        (Function.invFun ⇑(Cotangent.map (Presentation.ofCompHom Q P))
          (homologyOneToCotangent I Q x))))

include hB

end Algebra.NaiveCotangent.Adic
