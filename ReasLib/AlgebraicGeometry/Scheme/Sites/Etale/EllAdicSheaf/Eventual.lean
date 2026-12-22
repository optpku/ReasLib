/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential.ModNsmul
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf

/-!
# Eventual values of reduced ℓ-adic systems

The stages are limits of the actual quotient systems. Their transition maps are
induced by the canonical quotient reductions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

open CategoryTheory.SequentialInverseSystem
open CategoryTheory.Limits

variable {X : Scheme.{u}}
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The inverse-limit value of the reduced tower `G / ℓ^{k+1} G`. -/
def eventualFamily
    (G : SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (ℓ k : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  limit (G.modNsmulSystem ℓ k)

private theorem eventualReduction_isKilled {C : Type*} [Category* C] [Preadditive C]
    [HasCokernels C] (Y : C) (b : ℕ) :
    b • 𝟙 (nsmulCokernel Y b) = 0 := by
  apply (cancel_epi (cokernel.π (b • 𝟙 Y))).1
  simpa only [comp_nsmul, nsmul_comp, Category.comp_id, Category.id_comp, comp_zero]
    using cokernel.condition (b • 𝟙 Y)

private theorem eventualReduction_isAdic {C : Type*} [Category* C] [Preadditive C]
    [HasCokernels C] (Y : C) (m b : ℕ)
    (h : (b • 𝟙 (nsmulCokernel Y (b * m))) ≫ nsmulCokernelReduce Y m b = 0) :
    IsIso (cokernel.desc (b • 𝟙 (nsmulCokernel Y (b * m)))
      (nsmulCokernelReduce Y m b) h) := by
  let p := cokernel.π ((b * m) • 𝟙 Y)
  have hdesc : (b • 𝟙 Y) ≫ p ≫ cokernel.π (b • 𝟙 (nsmulCokernel Y (b * m))) = 0 := by
    calc
      _ = p ≫ (b • 𝟙 (nsmulCokernel Y (b * m))) ≫
          cokernel.π (b • 𝟙 (nsmulCokernel Y (b * m))) := by
        simp only [nsmul_comp, comp_nsmul, Category.id_comp]
      _ = 0 := by rw [cokernel.condition, comp_zero]
  let i := cokernel.desc (b • 𝟙 Y)
    (p ≫ cokernel.π (b • 𝟙 (nsmulCokernel Y (b * m)))) hdesc
  refine ⟨i, ?_, ?_⟩
  · apply (cancel_epi (cokernel.π (b • 𝟙 (nsmulCokernel Y (b * m))))).1
    apply (cancel_epi p).1
    simp [i, p, nsmulCokernelReduce]
  · apply (cancel_epi (cokernel.π (b • 𝟙 Y))).1
    simp [i, p, nsmulCokernelReduce, Category.assoc]

omit [HasSheafify X.smallEtaleTopology AddCommGrpCat] in
private theorem eventualFamily_isKilled
    (G : SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (ℓ k : ℕ) :
    (ℓ ^ (k + 1)) • 𝟙 (eventualFamily G ℓ k) = 0 := by
  change (ℓ ^ (k + 1)) • 𝟙 (limit (G.modNsmulSystem ℓ k)) = 0
  apply limit.hom_ext
  intro j
  have h : (ℓ ^ (k + 1)) • 𝟙 ((G.modNsmulSystem ℓ k).obj j) = 0 :=
    eventualReduction_isKilled (G.obj j) (ℓ ^ (k + 1))
  simpa only [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id, zero_comp,
    comp_zero] using congrArg (fun f ↦ limit.π (G.modNsmulSystem ℓ k) j ≫ f) h

variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]

/-- Late projections from the reduced system to its inverse limit are isomorphisms. -/
theorem isIso_limit_π
    (G : SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (h_eventuallyConstant : G.IsEventuallyConstantModNsmul ℓ) (k : ℕ) :
    ∃ N, ∀ n, N ≤ n → IsIso (limit.π (G.modNsmulSystem ℓ k) (op n)) := by
  obtain ⟨N, hN⟩ := h_eventuallyConstant k
  refine ⟨N, fun n hn ↦ ?_⟩
  exact hN.isIso_π_of_isLimit' (limit.isLimit (G.modNsmulSystem ℓ k))
    (op n) (homOfLE hn).op

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf
