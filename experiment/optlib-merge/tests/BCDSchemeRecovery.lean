/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import ReasLib.Analysis.Calculus.Gradient.Comp
import «experiment».«optlib-merge».tests.ProxViewsDataRecovery
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic
noncomputable section
open Set Bornology Filter Topology
open OptlibRecovery.ProxViews
namespace OptlibRecovery.BCDScheme
section diff
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : WithLp 2 (E × F) → ℝ}
lemma diff_from_l2 (h : Differentiable ℝ H) : Differentiable ℝ (H ∘ WithLp.toLp 2) :=
  h.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable

theorem diff_prod₁ (h : Differentiable ℝ H) (y : F) :
    Differentiable ℝ (fun x ↦ H (WithLp.toLp 2 (x, y))) :=
  (diff_from_l2 h).comp (differentiable_id.prodMk (differentiable_const y))
theorem diff_prod₂ (h : Differentiable ℝ H) (x : E) :
    Differentiable ℝ (fun y ↦ H (WithLp.toLp 2 (x, y))) :=
  (diff_from_l2 h).comp ((differentiable_const x).prodMk differentiable_id)
end diff
section prod_grad
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {H : WithLp 2 (E × F) → ℝ} {l : NNReal}
def grad_fst (H : WithLp 2 (E × F) → ℝ) (y : F) : E → E :=
  gradient (fun t ↦ H (WithLp.toLp 2 (t,y)))
def grad_fun_fst (H : WithLp 2 (E × F) → ℝ) := fun (x,y) ↦ grad_fst H y x
def grad_snd (H : WithLp 2 (E × F) → ℝ) (x : E) : F → F :=
  gradient (fun t ↦ H (WithLp.toLp 2 (x,t)))
def grad_fun_snd (H : WithLp 2 (E × F) → ℝ) := fun (x,y) ↦ grad_snd H x y
def grad_comp (H : WithLp 2 (E × F) → ℝ) (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  WithLp.toLp 2 (grad_fst H z.snd z.fst, grad_snd H z.fst z.snd)
def grad_fun_comp (H : WithLp 2 (E × F) → ℝ) := fun z ↦ grad_comp H z

theorem grad_fst_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).fst = grad_fst H z.snd z.fst := by
  let J : E →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E F)
  have hJ : HasFDerivAt (fun x => WithLp.toLp 2 (x,z.snd)) J z.fst :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp z.fst
      (hasFDerivAt_prodMk_left z.fst z.snd)
  have hg := ((h z).hasGradientAt).comp_hasFDerivAt hJ
  have he : J.adjoint (gradient H z) = (gradient H z).fst := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (gradient H z) (WithLp.toLp 2 (u,0)) = _
    simp [WithLp.prod_inner_apply]
  simpa only [he, Function.comp_def, grad_fst] using hg.gradient.symm

theorem grad_snd_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).snd = grad_snd H z.fst z.snd := by
  let J : F →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E F)
  have hJ : HasFDerivAt (fun y => WithLp.toLp 2 (z.fst,y)) J z.snd :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.hasFDerivAt.comp z.snd
      (hasFDerivAt_prodMk_right z.fst z.snd)
  have hg := ((h z).hasGradientAt).comp_hasFDerivAt hJ
  have he : J.adjoint (gradient H z) = (gradient H z).snd := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (gradient H z) (WithLp.toLp 2 (0,u)) = _
    simp [WithLp.prod_inner_apply]
  simpa only [he, Function.comp_def, grad_snd] using hg.gradient.symm

theorem grad_eq_block_grad (h : Differentiable ℝ H) : gradient H = grad_fun_comp H := by
  funext z
  apply (WithLp.equiv 2 (E × F)).injective
  apply Prod.ext
  · exact grad_fst_eq h z
  · exact grad_snd_eq h z

theorem lip_grad_fst_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_fst H z.snd z.fst) := by
  rw [lipschitzWith_iff_norm_sub_le] at hl ⊢
  intro z z'
  rw [← grad_fst_eq h, ← grad_fst_eq h]
  exact (WithLp.norm_fst_le E (gradient H z - gradient H z')).trans (hl z z')
theorem lip_grad_snd_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_snd H z.fst z.snd) := by
  rw [lipschitzWith_iff_norm_sub_le] at hl ⊢
  intro z z'
  rw [← grad_snd_eq h, ← grad_snd_eq h]
  exact (WithLp.norm_snd_le E (gradient H z - gradient H z')).trans (hl z z')
end prod_grad

section algorithm
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F]
variable {f : E → ℝ} {g : F → ℝ}
variable {H : WithLp 2 (E × F) → ℝ} {x0 : E} {y0 : F} {l : NNReal}
omit [InnerProductSpace ℝ E] [CompleteSpace E] [InnerProductSpace ℝ F] [CompleteSpace F] in
-- The source instance is retained by name; the existing transport gives properness.
@[implicit_reducible] def Proper_Prod : ProperSpace (WithLp 2 (E × F)) :=
  (WithLp.prod_antilipschitzWith_toLp 2 E F).properSpace
    (WithLp.prod_continuous_toLp 2 E F) (WithLp.toLp_surjective 2)

class ProblemData (f : E → ℝ) (g : F → ℝ) (H : WithLp 2 (E × F) → ℝ) (l : NNReal) : Prop where
  lbdf : BddBelow (f '' univ)
  lbdg : BddBelow (g '' univ)
  hf : LowerSemicontinuous f
  hg : LowerSemicontinuous g
  conf : ContDiff ℝ 1 H
  lpos : l > (0 : ℝ)
  lip : LipschitzWith l (gradient H)

structure BCD (f : E → ℝ) (g : F → ℝ) (H : WithLp 2 (E × F) → ℝ) (l : NNReal)
    (x0 : E) (y0 : F) extends ProblemData f g H l where
  x : ℕ → E
  y : ℕ → F
  x0 : x 0 = x0
  y0 : y 0 = y0
  c : ℕ → ℝ
  d : ℕ → ℝ
  s₁ : ∀ k, prox_prop (c k • f) (x k - c k • grad_fst H (y k) (x k)) (x (k+1))
  s₂ : ∀ k, prox_prop (d k • g) (y k - d k • grad_snd H (x (k+1)) (y k)) (y (k+1))

def BCD.z {self : BCD f g H l x0 y0} : ℕ → WithLp 2 (E × F) :=
  fun n ↦ WithLp.toLp 2 (self.x n, self.y n)
def BCD.ψ {_ : BCD f g H l x0 y0} := fun z : WithLp 2 (E × F) ↦ f z.fst + g z.snd + H z
variable {alg : BCD f g H l x0 y0}
omit [ProperSpace E] [ProperSpace F] in
lemma BCD.Hdiff {self : BCD f g H l x0 y0} : Differentiable ℝ H :=
  self.conf.differentiable (by norm_num)
omit [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F] in
lemma comp_norm_le (x : E) (y : F) : (‖x‖ ≤ ‖(x,y)‖) ∧ (‖y‖ ≤ ‖(x,y)‖) :=
  ⟨le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖⟩
omit [ProperSpace E] [ProperSpace F] in
lemma BCD.cpos (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) : ∀ k, 0 < alg.c k := by
  intro k; rw [ck]; exact div_pos zero_lt_one (mul_pos (by linarith) alg.lpos)
omit [ProperSpace E] [ProperSpace F] in
lemma BCD.dpos (γ : ℝ) (hγ : γ > 1) (dk : ∀ k, alg.d k = 1 / (γ * l)) : ∀ k, 0 < alg.d k := by
  intro k; rw [dk]; exact div_pos zero_lt_one (mul_pos (by linarith) alg.lpos)
omit [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F] in
private lemma sub_prod (x x1 : E) (y y1 : F) :
  WithLp.toLp 2 (x,y) - WithLp.toLp 2 (x1,y1) = WithLp.toLp 2 (x-x1,y-y1) := rfl

def BCD.A_kx k := (alg.c k)⁻¹ • (alg.x k - alg.x (k+1)) - grad_fst H (alg.y k) (alg.x k)
def BCD.A_ky k := (alg.d k)⁻¹ • (alg.y k - alg.y (k+1)) - grad_snd H (alg.x (k+1)) (alg.y k)
def BCD.A_k (k : ℕ) : WithLp 2 (E × F) := WithLp.toLp 2 (alg.A_kx k, alg.A_ky k)
def BCD.subdiff k := alg.A_k k + gradient H (WithLp.toLp 2 (alg.x (k+1),alg.y (k+1)))
end algorithm
section Assumption
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ}
variable {H : WithLp 2 (E × F) → ℝ} {x0 : E} {y0 : F} {l : NNReal}
theorem BCD.lip₁ {self : BCD f g H l x0 y0} : LipschitzWith l (grad_fun_comp H) := by
  obtain lip := self.lip
  rwa [grad_eq_block_grad self.Hdiff] at lip

theorem BCD.coordinate_lip {self : BCD f g H l x0 y0} :
    (∀ y, LipschitzWith l (grad_fst H y)) ∧ (∀ x, LipschitzWith l (grad_snd H x)) := by
  constructor
  · intro y
    rw [lipschitzWith_iff_norm_sub_le]
    intro x₁ x₂
    have h := (lip_grad_fst_of_lip self.Hdiff self.lip).norm_sub_le
      (WithLp.toLp 2 (x₁,y)) (WithLp.toLp 2 (x₂,y))
    simpa only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp,
      ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_fst] using h
  · intro x
    rw [lipschitzWith_iff_norm_sub_le]
    intro y₁ y₂
    have h := (lip_grad_snd_of_lip self.Hdiff self.lip).norm_sub_le
      (WithLp.toLp 2 (x,y₁)) (WithLp.toLp 2 (x,y₂))
    simpa only [WithLp.fst, WithLp.snd, WithLp.ofLp_toLp,
      ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_snd] using h
end Assumption
end OptlibRecovery.BCDScheme
