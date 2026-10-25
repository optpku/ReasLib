/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Shengyang Xu, Yuxuan Wu
-/
import «experiment».«optlib-merge».tests.ConstrainedLinearRecovery
import «experiment».«optlib-merge».tests.ConstrainedLocalRecovery
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import «experiment».«optlib-merge».tests.ConstrainedFoundationRecovery
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Matrix
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
lemma LICQ_existZ (x : EuclideanSpace ℝ (Fin n)) (LIx : p.LICQ x)
    {m : ℕ} (meq : m = (p.active_set x).card)
    {M : Matrix (p.active_set x) (Fin n) ℝ}
    (eq : M = fun i : (p.active_set x) ↦ if i.1 ∈ τ then (gradient (p.equality_constraints i) x).ofLp
        else (gradient (p.inequality_constraints i) x).ofLp):
    ∃ (Z : Matrix (Fin n) (Fin (n - m)) ℝ), M * Z = 0 ∧ Matrix.rank Z = (n - m) := by
  classical
  have hr : M.rank = m := by
    simpa [meq] using LICQ_Axfullrank x LIx eq
  let K := M.mulVecLin.ker
  have hdim : Module.finrank ℝ K = n - m := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    change M.rank + Module.finrank ℝ K = Module.finrank ℝ (Fin n → ℝ) at h
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega
  let b : Module.Basis (Fin (n - m)) ℝ K := (Module.finBasis ℝ K).reindex (finCongr hdim)
  let Z : Matrix (Fin n) (Fin (n - m)) ℝ := fun i j => (b j : Fin n → ℝ) i
  refine ⟨Z, ?_, ?_⟩
  · ext i j
    have h : M.mulVecLin (b j : Fin n → ℝ) = 0 := (b j).property
    exact congrFun h i
  · have hli := b.linearIndependent.map' K.subtype (LinearMap.ker_eq_bot.mpr K.subtype_injective)
    have hrank : Zᵀ.rank = Fintype.card (Fin (n - m)) := by
      apply LinearIndependent.rank_matrix
      exact hli
    simpa only [Matrix.rank_transpose, Fintype.card_fin] using hrank
end OptlibRecovery.Constrained

namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Matrix
variable {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
lemma LICQ_injM (z : EuclideanSpace ℝ (Fin n)) (m : ℕ)
    (Z : Matrix (Fin n) (Fin (n - m)) ℝ) (A : Matrix (p.active_set x) (Fin n) ℝ)
    (meq : m = (p.active_set x).card) (mlen : m ≤ n)
    (Afull : Matrix.rank A = m) (Zfull : Matrix.rank Z = (n - m))
    (AZorth : A * Z = 0) :
    A *ᵥ z.ofLp = 0 ∧ Zᵀ *ᵥ z.ofLp = 0 → z = 0 := by
  rintro ⟨eq1, eq2⟩
  apply WithLp.ofLp_injective
  change z.ofLp = 0
  let B : Matrix ((p.active_set x) ⊕ (Fin (n - m))) (Fin n) ℝ :=
    Matrix.of (Sum.elim (fun (i : (p.active_set x)) => A i) fun (i : Fin (n - m)) => Zᵀ i)
  let Bt : Matrix (Fin n) ((p.active_set x) ⊕ (Fin (n - m))) ℝ :=
    Matrix.of (fun i => Sum.elim (Aᵀ i) (Z i))
  have Bteq : Bt = Bᵀ := by ext i j; simp [Bt, B]; cases j <;> simp
  have Bzeq0 : B *ᵥ z.ofLp = Sum.elim (A *ᵥ z.ofLp) (Zᵀ *ᵥ z.ofLp) := by
    ext i; cases i <;> simp [B, mulVec, dotProduct]
  rw [eq1, eq2] at Bzeq0; simp at Bzeq0
  have aux : (p.active_set x).card + (n - m) = n := by
    rw [← meq]; rw [add_comm, Nat.sub_add_cancel]; exact mlen
  refine (inj_transpose_iff_inj_of_sq ?_).1 ?_ z.ofLp Bzeq0
  · simp; rw [aux]
  · intro v Btveq0
    let y := v ∘ Sum.inl
    let z := v ∘ Sum.inr
    have yeq : Bt *ᵥ (Sum.elim y (fun _ ↦ 0)) = Aᵀ *ᵥ y := by ext i; simp [Bt, mulVec, dotProduct]
    have zeq : Bt *ᵥ (Sum.elim (fun _ ↦ 0) z) = Z *ᵥ z := by ext i; simp [Bt, mulVec, dotProduct]
    have veq : v = (Sum.elim y (fun _ ↦ 0)) + (Sum.elim (fun _ ↦ 0) z) := by
      simp [y, z]; ext i; cases i <;> simp
    have eq : Bᵀ *ᵥ v = Aᵀ *ᵥ y + Z *ᵥ z := by rw [veq, ← Bteq, mulVec_add, yeq, zeq]
    rw [eq] at Btveq0
    have yzero : y = 0 := by
      have h : A *ᵥ (Aᵀ *ᵥ y + Z *ᵥ z) = 0 := by rw [Btveq0]; simp
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, AZorth] at h; simp at h
      refine (inj_iff_full_finrank ?_).1 ?_ y h
      · simp
      · simp; rw [← meq, Afull]
    have yzero' : (Sum.elim y (fun _ : (Fin (n - m)) ↦ 0)) = 0 := by
      ext i; cases i <;> simp [yzero]
    have zzero : z = 0 := by
      have h : Zᵀ *ᵥ (Aᵀ *ᵥ y + Z *ᵥ z) = 0 := by rw [Btveq0]; simp
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, ← transpose_mul, AZorth] at h; simp at h
      refine (inj_iff_full_finrank ?_).1 ?_ z h
      · simp
      · simp; rw [rank_transpose_mul_self, Zfull]
    have zzero' : (Sum.elim (fun _ : (p.active_set x) ↦ 0) z) = 0 := by
      ext i; cases i <;> simp [zzero]
    rw [veq, yzero', zzero']; simp

end OptlibRecovery.Constrained

namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem InnerProductSpace Matrix
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
lemma LICQ_strictfderiv_Ax_elem {x : EuclideanSpace ℝ (Fin n)}
    (c : EuclideanSpace ℝ (Fin n) → ((p.active_set x) → ℝ))
    (ceq : c = fun z ↦ (fun i : (p.active_set x) ↦ if i.1 ∈ τ then (p.equality_constraints i) z
      else (p.inequality_constraints i) z))
    (gradc : EuclideanSpace ℝ (Fin n) → ((p.active_set x) → (EuclideanSpace ℝ (Fin n))))
    (gradceq : gradc = fun z ↦ (fun i : (p.active_set x) ↦ if i.1 ∈ τ then
      gradient (p.equality_constraints i) z else gradient (p.inequality_constraints i) z))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (p.active_set x) (Fin n) ℝ)
    (Aeq : A = fun z ↦ (fun i ↦ (gradc z i).ofLp))
    (Jz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x))
    (Jzeq : Jz = fun z ↦ (LinearMap.toContinuousLinearMap (toEuclideanLin (A z))))
    (conte : ∀ i ∈ τ, ContDiffAt ℝ (1 : ℕ) (equality_constraints p i) x)
    (conti : ∀ i ∈ σ, ContDiffAt ℝ (1 : ℕ) (inequality_constraints p i) x) :
    ∀ (i : { x_1 // x_1 ∈ active_set x }),
    HasStrictFDerivAt (fun x ↦ c x i) ((EuclideanSpace.proj i).comp (Jz x)) x := by
  subst c
  subst gradc
  subst A
  subst Jz
  intro i
  have heq (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hc : ContDiffAt ℝ (1 : ℕ) f x)
      (hi : (if i.1 ∈ τ then gradient (p.equality_constraints i) x else
        gradient (p.inequality_constraints i) x) = gradient f x) :
      HasStrictFDerivAt f
        ((EuclideanSpace.proj i).comp
          (LinearMap.toContinuousLinearMap
            (toEuclideanLin (fun j : p.active_set x =>
              (if j.1 ∈ τ then gradient (p.equality_constraints j) x else
                gradient (p.inequality_constraints j) x).ofLp)))) x := by
    convert hc.hasStrictFDerivAt (by simp) using 1
    ext y
    rw [hc.differentiableAt_one.hasGradientAt.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.comp_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, ← hi, PiLp.inner_apply, mul_comm]
  by_cases hi : i.1 ∈ τ
  · simpa [hi] using heq (p.equality_constraints i) (conte i hi) (by simp [hi])
  · have hiσ : i.1 ∈ σ := by
      obtain hτ | hσ := Finset.mem_union.mp i.2
      · exact False.elim (hi hτ)
      · exact (Finset.mem_filter.mp hσ).1
    simpa [hi] using heq (p.inequality_constraints i) (conti i hiσ) (by simp [hi])
end OptlibRecovery.Constrained

namespace OptlibRecovery.Constrained
open Constrained_OptimizationProblem Topology Filter
variable {n : ℕ} {τ σ : Finset ℕ}
variable {p : Constrained_OptimizationProblem (EuclideanSpace ℝ (Fin n)) τ σ}
lemma LICQ_implicit_f {x : EuclideanSpace ℝ (Fin n)} {m : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {Mx : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)}
    {Rz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)}
    {Rt : ℝ → EuclideanSpace ℝ (p.active_set x) × (Fin (n - m) → ℝ)}
    (Rteq : Rt = fun t ↦ t • Mx v) (Rxeq0 : Rz x = 0)
    (Rzgrad : HasStrictFDerivAt Rz Mx x) (Mxsurj : LinearMap.range Mx.toLinearMap = ⊤) :
    ∃ (N : ℕ) (d : ℕ → EuclideanSpace ℝ (Fin n)), (∀ m ≥ N, Rz (d m) = Rt (1 / m)) ∧
      (Filter.Tendsto d atTop (𝓝 x)) := by
  let g := Rzgrad.implicitFunction Rz Mx Mxsurj
  have ht : Tendsto (fun k : ℕ => Rt (1 / (k : ℝ))) atTop (𝓝 (Rz x)) := by
    rw [Rteq, Rxeq0]
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0)).smul
      (tendsto_const_nhds (x := Mx v)))
  have hz : Tendsto (fun _ : ℕ => (0 : Mx.ker)) atTop (𝓝 0) := tendsto_const_nhds
  have hp := ht.prodMk_nhds hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.eventually
    (Rzgrad.map_implicitFunction_eq Mxsurj))
  exact ⟨N, (fun k => g (Rt (1 / (k : ℝ))) 0), hN,
    Rzgrad.tendsto_implicitFunction Mxsurj ht hz⟩
end OptlibRecovery.Constrained
