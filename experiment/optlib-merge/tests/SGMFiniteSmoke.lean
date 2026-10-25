import ReasLib.Optimization.Algorithms.Subgradient.SubgradientMethod
import experiment.«optlib-merge».tests.SGMFiniteRecovery
noncomputable section
open Set InnerProductSpace Finset OptlibRecovery.SubgradientMethod

-- A zero step is admissible at a selected support; there is no strict-step hypothesis.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f:E→ℝ} {x g:E} (hg:g∈innerProductSubdifferentialAt f x) (z:E) :
    2*(0:ℝ)*(f x-f z) ≤ ‖x-z‖^2-‖x-(0:ℝ) • g-z‖^2+(0:ℝ)^2*‖g‖^2 :=
  subgradient_step_potential hg (le_refl 0) z

-- An empty prefix imposes no assumptions on any trajectory entry or objective.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f:E→ℝ) (x g:ℕ→E) (a:ℕ→ℝ) (z:E) (b:ℝ) :
    2*(∑ i∈Finset.range 0,a i)*(b-f z) ≤
      ‖x 0-z‖^2-‖x 0-z‖^2+∑ i∈Finset.range 0,(a i)^2*‖g i‖^2 :=
  subgradient_weighted_lower_bound 0 (by simp) (by simp) (by simp) z b (by simp)

-- The affine objective has no minimizer; the comparison point remains arbitrary.
example (x a z:ℝ) (ha:0≤a) :
    2*a*(x-z) ≤ ‖x-z‖^2-‖x-a • (1:ℝ)-z‖^2+a^2*‖(1:ℝ)‖^2 := by
  apply subgradient_step_potential (f:=fun u:ℝ=>u) ?_ ha z
  rw [mem_innerProductSubdifferentialAt_iff,←subdifferentialWithinAt_univ]
  intro y hy
  simp only [toDualMap_apply_apply,Real.inner_apply,one_mul]
  linarith

-- The general source rate is available on incomplete inner-product spaces and any comparator.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f:E→ℝ} (x₀ z:E) (alg:subgradient_method f x₀) (k:ℕ) :
    2*(∑ i∈Finset.range (k+1),alg.a i)*
      (sInf {v | ∃i∈Finset.range (k+1),f (alg.x i)=v}-f z) ≤
      ‖x₀-z‖^2+(alg.G:ℝ)^2*∑ i∈Finset.range (k+1),(alg.a i)^2 :=
  subgradient_method_converge z x₀ (alg:=alg) k

-- Source fixed-step specialization keeps its original CompleteSpace binder, including k=0.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f:E→ℝ} (x₀ z:E) (alg:subgradient_method f x₀) {t:ℝ}
    (ht:∀n,alg.a n=t) :
    sInf {f (alg.x i) | i∈Finset.range (0+1)}-f z ≤
      ‖x₀-z‖^2/(2*((0:ℕ)+1)*t)+(alg.G:ℝ)^2*t/2 :=
  subgradient_method_fix_step_size z x₀ ht 0

-- Fixed-distance specialization uses a positive distance, not an assumed positive norm bound.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f:E→ℝ} (x₀ z:E) (alg:subgradient_method f x₀) {s:ℝ}
    (hm:IsMinOn f univ z) (ha:∀n,alg.a n*‖alg.g n‖=s) (hs:0<s) :
    sInf {v | ∃i∈Finset.range (0+1),f (alg.x i)=v}-f z ≤
      (alg.G:ℝ)*‖x₀-z‖^2/(2*((0:ℕ)+1)*s)+(alg.G:ℝ)*s/2 :=
  subgradient_method_fixed_distance z x₀ hm ha hs 0
