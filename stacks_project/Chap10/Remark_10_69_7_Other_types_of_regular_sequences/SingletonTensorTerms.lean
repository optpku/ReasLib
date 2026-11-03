/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.RingTheory.Regular.Category
public import stacks_project.Chap10.Remark_10_69_7_Other_types_of_regular_sequences.EmptyKoszulBasics

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Set
open scoped Pointwise TensorProduct

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

/-- Helper for Remark 10.69.7 (Other types of regular sequences): in each degree, tensoring any
chain complex with `single₀ M` collapses to tensoring the corresponding term with `M` on the
right. -/
noncomputable def tensor_single₀_X_iso_tensorRight {A : Type u} [CommRing A]
    (K : ChainComplex (ModuleCat A) ℕ) (M : Type u) [AddCommGroup M] [Module A M] (n : ℕ) :
    ((HomologicalComplex.tensorObj K
        ((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A M))).X n) ≅
      (((tensoringRight (ModuleCat A)).obj (ModuleCat.of A M)).obj (K.X n)) := by
  let S := (ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A M)
  let X :
      CategoryTheory.GradedObject (ℕ × ℕ) (ModuleCat A) :=
    ((CategoryTheory.GradedObject.mapBifunctor (curriedTensor (ModuleCat A)) ℕ ℕ).obj K.X).obj S.X
  let c :
      CategoryTheory.GradedObject.CofanMapObjFun X (fun p : ℕ × ℕ => p.1 + p.2) n :=
    CategoryTheory.GradedObject.CofanMapObjFun.mk X (fun p : ℕ × ℕ => p.1 + p.2) n
      ((((tensoringRight (ModuleCat A)).obj (ModuleCat.of A M)).obj (K.X n)))
      (fun p hp => by
        rcases p with ⟨i, j⟩
        -- Only the `(n, 0)` summand survives, since `single₀ M` is zero away from degree `0`.
        by_cases hj : j = 0
        · subst hj
          have hi' : i = n := by simpa using hp
          exact
            (((tensoringRight (ModuleCat A)).obj (ModuleCat.of A M)).mapIso (K.XIsoOfEq hi')).hom
        · exact
            (IsInitial.isInitialObj ((curriedTensor (ModuleCat A)).obj (K.X i)) _
              ((HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
                (ModuleCat.of A M) j hj).isInitial)).to _)
  have hc : IsColimit c := by
    refine mkCofanColimit _ (fun s => ?_) (fun s a => ?_) ?_
    · -- The universal map is determined by the surviving `(n, 0)` summand.
      exact s.inj ⟨⟨n, 0⟩, by simp⟩
    · rcases a with ⟨⟨i, j⟩, hij⟩
      by_cases hj : j = 0
      · subst hj
        have hi' : i = n := by simpa using hij
        subst hi'
        have hhij :
            hij = (by simp : (i, 0) ∈ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' ({i} : Set ℕ)) := by
          apply Subsingleton.elim
        cases hhij
        dsimp [c, CategoryTheory.GradedObject.CofanMapObjFun.mk]
        simp only [Functor.mapIso_refl, Iso.refl_hom]
        exact Category.id_comp _
      · apply IsInitial.hom_ext
        exact IsInitial.isInitialObj ((curriedTensor (ModuleCat A)).obj (K.X i)) _
          ((HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
            (ModuleCat.of A M) j hj).isInitial)
    · intro s m hm
      have h := hm ⟨⟨n, 0⟩, by simp⟩
      dsimp [c, CategoryTheory.GradedObject.CofanMapObjFun.mk] at h
      simp only [Functor.mapIso_refl, Iso.refl_hom] at h
      exact (Category.id_comp m).symm.trans h
  -- This is exactly the coproduct comparison between the tensor complex and termwise tensoring.
  exact
    (CategoryTheory.GradedObject.CofanMapObjFun.iso (j := n) hc).symm

/-- Helper for Remark 10.69.7 (Other types of regular sequences): the unique-coordinate free module
`Fin 1 → A` identifies with `A` itself. -/
noncomputable def fin_one_module_iso {A : Type u} [CommRing A] :
    ModuleCat.of A (Fin 1 → A) ≅ ModuleCat.of A A :=
  (LinearEquiv.funUnique (Fin 1) A A).toModuleIso

/-- Helper for Remark 10.69.7 (Other types of regular sequences): composing the zero morphism with
the scalar-multiplication map still gives the zero morphism. -/
theorem zero_comp_smulShortComplex_f {A : Type u} [CommRing A]
    (X : ModuleCat A) (M : Type u) [AddCommGroup M] [Module A M] {r : A} :
    (0 : X ⟶ ModuleCat.of A M) ≫ (ModuleCat.smulShortComplex (ModuleCat.of A M) r).f = 0 := by
  -- Proof comment: this is the defining zero-composition property in the normalized short
  -- complex `0 → M --r→ M`.
  simpa using
    (show (0 : X ⟶ ModuleCat.of A M) ≫ (ModuleCat.smulShortComplex (ModuleCat.of A M) r).f = 0
      from zero_comp)

/-- Helper for Remark 10.69.7 (Other types of regular sequences): under the left unitor, scalar
multiplication on the tensor-unit factor is identified with scalar multiplication on the
coefficient module. -/
theorem smul_tensor_left_unitor_naturality {A : Type u} [CommRing A]
    (M : Type u) [AddCommGroup M] [Module A M] {r : A} :
    ((ModuleCat.ofHom (r • LinearMap.id) : ModuleCat.of A A ⟶ ModuleCat.of A A) ▷
        ModuleCat.of A M) ≫
        (λ_ (ModuleCat.of A M)).hom =
      (λ_ (ModuleCat.of A M)).hom ≫
        (ModuleCat.ofHom (r • LinearMap.id) : ModuleCat.of A M ⟶ ModuleCat.of A M) := by
  -- Proof comment: both composites send `a ⊗ m` to `(r * a) • m`, so extensionality on tensors
  -- reduces the statement to the defining formula for the left unitor.
  ext x
  simp [ModuleCat.hom_whiskerRight, ModuleCat.hom_hom_leftUnitor]

end RingTheory.Sequence
