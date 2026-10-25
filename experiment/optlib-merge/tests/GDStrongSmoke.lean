import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescentStrongConvex
import ReasLib.Analysis.Calculus.LSmooth.StrongConvex
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import experiment.«optlib-merge».tests.GDDataRecovery
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {m : ℝ} {L : NNReal}

-- Zero steps are accepted by the two-point estimate.
example (hf : is_l_smooth_on f univ L) (hs : StrongConvexOn univ m f)
    (hm : 0<m) (hL : 0<L) (x y : E) : ‖x-y‖^2 ≤ ‖x-y‖^2 := by
  have h := hf.strongConvex_gradient_step_contract hs hm hL
    (a:=0) (by norm_num) (by positivity) x y
  simpa only [zero_smul,sub_zero,zero_mul,one_mul] using h

-- A zero-step trajectory has factor one, without a positive step assumption.
example (hf : is_l_smooth_on f univ L) (hs : StrongConvexOn univ m f)
    (hm : 0<m) (hL : 0<L) {x : ℕ → E} (hu : ∀ k, x (k+1)=x k)
    {z : E} (hz : gradient f z=0) (k : ℕ) : ‖x k-z‖^2 ≤ ‖x 0-z‖^2 := by
  simpa using hf.strongConvex_gradient_descent_rate hs hm hL
    (a:=0) (by norm_num) (by positivity) (fun k ↦ by simpa using hu k) hz k

-- Initial index zero uses the canonical geometric-sequence base case.
example (hf : is_l_smooth_on f univ L) (hs : StrongConvexOn univ m f)
    (hm : 0<m) (hL : 0<L) {a : ℝ} (ha : 0≤a) (hstep : a≤2/(m+L))
    {x : ℕ → E} (hu : ∀ k, x (k+1)=x k-a • gradient f (x k))
    {z : E} (hz : gradient f z=0) : ‖x 0-z‖^2 ≤ ‖x 0-z‖^2 := by
  have h := hf.strongConvex_gradient_descent_rate hs hm hL ha hstep hu hz 0
  simpa only [pow_zero,one_mul] using h

-- Minima are consumers of the stationary-point interface through pointwise Fermat.
example (hf : is_l_smooth_on f univ L) (hs : StrongConvexOn univ m f)
    (hm : 0<m) (hL : 0<L) {a : ℝ} (ha : 0≤a) (hstep : a≤2/(m+L))
    {x : ℕ → E} (hu : ∀ k, x (k+1)=x k-a • gradient f (x k))
    {z : E} (hz : IsMinOn f univ z) (k : ℕ) :
    ‖x k-z‖^2 ≤ (1-a*(2*m*(L : ℝ)/(m+L)))^k*‖x 0-z‖^2 := by
  have hzero := (hz.isLocalMin (by simp)).hasFDerivAt_eq_zero (hf.1 z (mem_univ z)).hasGradientAt.hasFDerivAt
  have hg : gradient f z=0 := (toDual ℝ E).injective (by simpa using hzero)
  exact hf.strongConvex_gradient_descent_rate hs hm hL ha hstep hu hg k

-- At m=L=a=1 the contraction factor is zero: every step has the same output.
example (hf : is_l_smooth_on f univ 1) (hs : StrongConvexOn univ 1 f) (x y : E) :
    x-gradient f x = y-gradient f y := by
  have h := hf.strongConvex_gradient_step_contract hs (by norm_num) (by norm_num)
    (a:=1) (by norm_num) (by norm_num) x y
  simp only [one_smul] at h
  norm_num at h
  exact sub_eq_zero.mp h

-- A zero-dimensional space permits m>L; the interface must not exclude it.
example (x y : EuclideanSpace ℝ (Fin 0)) :
    (2:ℝ)/3*‖x-y‖^2 + 1/3*‖gradient (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0:ℝ)) x-
      gradient (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0:ℝ)) y‖^2 ≤
      inner ℝ (gradient (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0:ℝ)) x-
      gradient (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0:ℝ)) y) (x-y) := by
  have hf : is_l_smooth_on (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0:ℝ)) univ 1 := by
    apply is_l_smooth_on_iff.mpr
    exact ⟨fun _ _ ↦ differentiableAt_const 0, fun _ _ _ _ ↦ by simp⟩
  have hs : StrongConvexOn univ 2 (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0:ℝ)) := by
    refine ⟨convex_univ, ?_⟩
    intro u hu v hv a b ha hb hab
    have hu0 : u=0 := Subsingleton.elim _ _
    have hv0 : v=0 := Subsingleton.elim _ _
    simp [hu0,hv0]
  have h := hf.strongConvex_gradient_pairing hs (by norm_num) (by norm_num) x y
  norm_num at h ⊢
  exact h

-- Normalized explicit data is consumed without constructing the old algorithm class.
example {g : E → E} {x0 : E} (p : OptlibRecovery.GD.FixedData f g x0)
    (hs : StrongConvexOn univ m f) (hm : 0<m) (hstep : p.a≤2/(m+p.L))
    {z : E} (hz : gradient f z=0) (k : ℕ) :
    ‖p.x k-z‖^2 ≤ (1-p.a*(2*m*(p.L : ℝ)/(m+p.L)))^k*‖x0-z‖^2 := by
  simpa only [p.initial] using p.smooth.strongConvex_gradient_descent_rate hs hm p.L_pos
    p.step_pos.le hstep p.update hz k

-- The pairing estimate also gives uniqueness of stationary points, with no minimum hypothesis.
example (hf : is_l_smooth_on f univ L) (hs : StrongConvexOn univ m f)
    (hm : 0<m) (hL : 0<L) {x y : E} (hx : gradient f x=0) (hy : gradient f y=0) : x=y := by
  have hp := hf.strongConvex_gradient_pairing hs hm hL x y
  simp only [hx,hy,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,
    add_zero,inner_zero_left] at hp
  have hc : 0 < m*(L : ℝ)/(m+L) := by positivity
  have he : m*(L : ℝ)/(m+L)*‖x-y‖^2=0 := le_antisymm hp (mul_nonneg hc.le (sq_nonneg _))
  have hsq : ‖x-y‖^2=0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
