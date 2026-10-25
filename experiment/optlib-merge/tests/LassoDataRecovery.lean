import Mathlib.Analysis.CStarAlgebra.Matrix
import experiment.«optlib-merge».tests.LassoAnalysisRecovery
import experiment.«optlib-merge».tests.LassoProxRecovery
import experiment.«optlib-merge».tests.PGRecovery
noncomputable section
open Set Matrix
namespace OptlibRecovery.LassoData
variable {n m : ℕ+}
def smoothPart (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (1/2)*‖WithLp.toLp 2 (A *ᵥ x-b)‖^2
def field (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x-b))
def nonsmoothPart (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := μ • ∑ i : Fin n, ‖x i‖
def gramMap (A : Matrix (Fin m) (Fin n) ℝ) := (Aᵀ*A).toEuclideanLin.toContinuousLinearMap
def gramNorm (A : Matrix (Fin m) (Fin n) ℝ) : NNReal := ‖gramMap A‖₊
def reciprocalStep (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := 1/(gramNorm A:ℝ)

structure LASSO (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ)
    (μpos : 0<μ) (Ane0 : A≠0) (x₀ : EuclideanSpace ℝ (Fin n)) where
  f : EuclideanSpace ℝ (Fin n) → ℝ
  h : EuclideanSpace ℝ (Fin n) → ℝ
  f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  L : NNReal
  t : ℝ
  xm : EuclideanSpace ℝ (Fin n)
  x : ℕ → EuclideanSpace ℝ (Fin n)
  y : ℕ → EuclideanSpace ℝ (Fin n)
  feq : f=smoothPart A b
  f'eq : f'=field A b
  heq : h=nonsmoothPart μ
  teq : t=1/(L:ℝ)
  Leq : L=gramNorm A
  minphi : IsMinOn (f+h) univ xm
  ori : x 0=x₀
  update1 : ∀ k:ℕ, y k=x k-t • f' (x k)
  update2 : ∀ k:ℕ, x (k+1)=WithLp.toLp 2 (fun i:Fin n => Real.sign (y k i)*max (|y k i|-t*μ) 0)

structure FixedData (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) where
  xm : EuclideanSpace ℝ (Fin n)
  x : ℕ → EuclideanSpace ℝ (Fin n)
  y : ℕ → EuclideanSpace ℝ (Fin n)
  minphi : IsMinOn (smoothPart A b+nonsmoothPart μ) univ xm
  ori : x 0=x₀
  update1 : ∀ k:ℕ, y k=x k-reciprocalStep A • field A b (x k)
  update2 : ∀ k:ℕ, x (k+1)=WithLp.toLp 2
    (fun i:Fin n => Real.sign (y k i)*max (|y k i|-reciprocalStep A*μ) 0)

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {μ : ℝ}
  {μpos : 0<μ} {Ane0 : A≠0} {x₀ : EuclideanSpace ℝ (Fin n)}
def fixedDataEquiv : LASSO A b μ μpos Ane0 x₀ ≃ FixedData A b μ x₀ where
  toFun p := {
    xm:=p.xm,x:=p.x,y:=p.y
    minphi:=by simpa only [←p.feq,←p.heq] using p.minphi
    ori:=p.ori
    update1:=by
      have ht : p.t=reciprocalStep A := by rw [p.teq,p.Leq]; rfl
      simpa only [←p.f'eq,←ht] using p.update1
    update2:=by
      have ht : p.t=reciprocalStep A := by rw [p.teq,p.Leq]; rfl
      simpa only [←ht] using p.update2 }
  invFun p := {
    f:=smoothPart A b,h:=nonsmoothPart μ,f':=field A b,L:=gramNorm A,t:=reciprocalStep A
    xm:=p.xm,x:=p.x,y:=p.y,feq:=rfl,f'eq:=rfl,heq:=rfl,teq:=rfl,Leq:=rfl
    minphi:=p.minphi,ori:=p.ori,update1:=p.update1,update2:=p.update2 }
  left_inv p := by
    rcases p with ⟨f,h,g,L,t,xm,x,y,hf,hg,hh,ht,hL,hm,ho,h1,h2⟩
    subst f; subst g; subst h; subst L; subst t
    rfl
  right_inv p := by cases p; rfl

theorem fixedDataEquiv_x (p:LASSO A b μ μpos Ane0 x₀) : (fixedDataEquiv p).x=p.x := rfl
theorem fixedDataEquiv_y (p:LASSO A b μ μpos Ane0 x₀) : (fixedDataEquiv p).y=p.y := rfl
theorem fixedDataEquiv_xm (p:LASSO A b μ μpos Ane0 x₀) : (fixedDataEquiv p).xm=p.xm := rfl

private lemma gramNorm_pos (hA : A≠0) : 0<(gramNorm A:ℝ) := by
  change 0<‖gramMap A‖
  apply norm_pos_iff.mpr
  intro hz
  have hg : Aᵀ*A=0 := (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).injective
    (by simpa [gramMap] using hz)
  exact hA (OptlibRecovery.LassoAlgebra.Transpose_mul_self_eq_zero.mp hg)

-- Preserve the original instance's explicit p parameter; do not require [p].
instance toPG (p:LASSO A b μ μpos Ane0 x₀) : OptlibRecovery.PG.proximal_gradient_method p.f p.h p.f' x₀ where
  xm:=p.xm
  t:=p.t
  x:=p.x
  L:=p.L
  fconv:=by rw [p.feq]; exact OptlibRecovery.LassoAnalysis.affine_sq_convex (n:=n) (m:=m)
  hconv:=by
    rw [p.heq]
    exact (OptlibRecovery.LassoAnalysis.norm_one_convex (n:=n)).smul μpos.le
  h₁:=by rw [p.feq,p.f'eq]; exact OptlibRecovery.LassoAnalysis.affine_sq_gradient (n:=n) (m:=m)
  h₂:=by
    rw [lipschitzWith_iff_norm_sub_le,p.f'eq,p.Leq]
    intro u v
    have heq : field A b u-field A b v=gramMap A u-gramMap A v := by
      ext i
      simp [field,gramMap,Matrix.mulVec_sub,Matrix.mulVec_mulVec]
    rw [heq]
    exact (lipschitzWith_iff_norm_sub_le.mp (gramMap A).lipschitz) u v
  h₃:=by
    rw [p.heq]
    have hs : Continuous (fun u:EuclideanSpace ℝ (Fin n) => ∑ i:Fin n, ‖u i‖) :=
      continuous_finsetSum Finset.univ (fun i _ => (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).norm)
    exact (continuous_const.mul hs).continuousOn
  minphi:=p.minphi
  tpos:=by rw [p.teq,p.Leq]; exact one_div_pos.mpr (gramNorm_pos Ane0)
  step:=p.teq.le
  ori:=p.ori
  hL:=by rw [p.Leq]; exact gramNorm_pos Ane0
  update:=by
    intro k
    apply OptlibRecovery.LassoProx.norm_one_proximal (n:=n) p.heq
      (p.x k-p.t • p.f' (p.x k)) (p.x (k+1))
    · rw [p.teq,p.Leq]; exact one_div_pos.mpr (gramNorm_pos Ane0)
    · exact μpos
    · intro i
      rw [p.update2 k,p.update1 k]

theorem toPG_x (p:LASSO A b μ μpos Ane0 x₀) : (toPG p).x=p.x := rfl
theorem toPG_t (p:LASSO A b μ μpos Ane0 x₀) : (toPG p).t=p.t := rfl
theorem toPG_xm (p:LASSO A b μ μpos Ane0 x₀) : (toPG p).xm=p.xm := rfl
theorem toPG_L (p:LASSO A b μ μpos Ane0 x₀) : (toPG p).L=p.L := rfl

theorem LASSO_converge {alg:LASSO A b μ μpos Ane0 x₀} : ∀ k:ℕ+,
    alg.f (alg.x k)+alg.h (alg.x k)-alg.f alg.xm-alg.h alg.xm ≤
      (alg.L:ℝ)/(2*k)*‖x₀-alg.xm‖^2 := by
  intro k
  exact OptlibRecovery.PG.lasso_shaped_rate (alg:=toPG alg) alg.teq k
end OptlibRecovery.LassoData
