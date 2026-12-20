/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Morita/End.lean
-/

module

public import Mathlib.RingTheory.Morita.Matrix
public import ReasLib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.RingTheory.Morita.MatrixAction
import Mathlib.Tactic.CrossRefAttribute

/-! # Endomorphism rings under Morita equivalence

For a matrix algebra, the Morita equivalence identifies endomorphisms of
the column module with right multiplication by coefficients.
-/

@[expose] public section

universe w u v

open CategoryTheory

namespace MoritaEquivalence

variable {R : Type u} [CommSemiring R] {A : Type v} [Ring A] [Algebra R A]
  {B : Type w} [Ring B] [Algebra R B]

/-- A Morita equivalence `e : MoritaEquivalence R A B` induces a ring isomorphism
`Module.End A M ≃+* Module.End B (e.eqv.functor.obj M)` for every `A`-module `M`. -/
noncomputable def endRingEquiv (e : MoritaEquivalence R A B) (M : ModuleCat A) :
    Module.End A M ≃+* Module.End B (e.eqv.functor.obj M) :=
  (ModuleCat.endRingEquiv M).symm.trans <|
    (e.eqv.fullyFaithfulFunctor.ringEquivEnd M).trans (ModuleCat.endRingEquiv _)

@[simp]
lemma endRingEquiv_apply_apply (e : MoritaEquivalence R A B) (M : ModuleCat A)
    (f : Module.End A M) (x : e.eqv.functor.obj M) : (e.endRingEquiv M f) x =
    (e.eqv.functor.map (ModuleCat.ofHom f)).hom x := rfl

end MoritaEquivalence

open scoped Matrix.Module

/-- A scalar action factoring through the same scalars on the source and target
commutes with every linear map between them. -/
theorem LinearMap.CompatibleSMul.of_smul_eq {R S M N : Type*} [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [SMul R M] [Module S M] [SMul R N] [Module S N]
    (e : R → S) (hM : ∀ (a : R) (x : M), a • x = e a • x)
    (hN : ∀ (a : R) (x : N), a • x = e a • x) :
    LinearMap.CompatibleSMul M N R S where
  map_smul f a x := by rw [hM, hN, map_smul]

namespace Module.End

variable (R : Type*) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (D : Type*) [Ring D] [Algebra R D]

/-- The matrix Morita equivalence on endomorphisms of the regular module. -/
@[stacks 074E "(4) second part"]
noncomputable def matrixAlgEquiv :
    Module.End D D ≃ₐ[R] Module.End (Matrix ι ι D) (ι → D) :=
  .ofRingEquiv (f := (moritaEquivalenceMatrix D R (Classical.arbitrary ι)).endRingEquiv
    (.of D D)) fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- The commutant of the full matrix action on column vectors is the opposite ring. -/
@[stacks 074E "the opposite ring as endomorphisms of the column module"]
noncomputable def matrixEquivOpposite :
    Module.End (Matrix ι ι D) (ι → D) ≃ₐ[R] Dᵐᵒᵖ :=
  ((AlgEquiv.moduleEndSelf R).trans (matrixAlgEquiv R ι D)).symm

@[simp]
theorem matrixEquivOpposite_symm_apply (x : Dᵐᵒᵖ) (v : ι → D) :
    (matrixEquivOpposite R ι D).symm x v = fun i ↦ v i * x.unop :=
  rfl

/-- Each standard basis vector recovers the right multiplication scalar. -/
theorem matrixEquivOpposite_apply (f : Module.End (Matrix ι ι D) (ι → D)) (i : ι) :
    matrixEquivOpposite R ι D f = MulOpposite.op (f (Pi.single i 1) i) := by
  obtain ⟨x, rfl⟩ := (matrixEquivOpposite R ι D).symm.surjective f
  simp

section

variable {k A B M : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A]
    [Algebra k B] [AddCommMonoid M] [Module A M] [Module B M] [Module k M]
    [IsScalarTower k A M] [IsScalarTower k B M]

/-- Two actions related by an algebra equivalence have the same linear endomorphisms. -/
def equivOfCompatibleAction (e : A ≃ₐ[k] B) (h : ∀ (a : A) (x : M), a • x = e a • x) :
    Module.End A M ≃ₐ[k] Module.End B M :=
  have h' : ∀ (b : B) (x : M), b • x = e.symm b • x := fun b x ↦ by simp [h]
  have : LinearMap.CompatibleSMul M M B A := .of_smul_eq e.symm h' h'
  have : LinearMap.CompatibleSMul M M A B := .of_smul_eq e h h
  .ofAlgHom (AlgHom.ofLinearMap (LinearMap.restrictScalarsₗ _ _ _ _ _) rfl (fun _ _ ↦ rfl))
    (AlgHom.ofLinearMap (LinearMap.restrictScalarsₗ _ _ _ _ _) rfl (fun _ _ ↦ rfl)) rfl rfl

end

end Module.End
