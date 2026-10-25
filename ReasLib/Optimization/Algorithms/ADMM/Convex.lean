/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen, Chenyi Li
-/
module
public import ReasLib.Optimization.Algorithms.ADMM.Scheme
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Optimization.Algorithms.ADMM.Convergence
public import ReasLib.Optimization.Algorithms.ADMM.Descent
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Analysis.Normed.Convex
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic
noncomputable section
/-! # Convex ADMM

Convex two-block ADMM: Hilbert-space descent and square summability, followed
by finite-dimensional convergence to a KKT point. The objective-free energy convergence criterion
remains in `ADMM.Convergence`. Internal proof stages are private.
-/
namespace ADMM
open Set InnerProductSpace Topology Filter InnerProduct Bornology Metric Real
open scoped Pointwise NNReal
section Hilbert
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-! # Convex ADMM energy and terminal convergence

The public orbit, KKT condition and potential are defined in `ADMM.Scheme`.
The proof uses one private convex-orbit bundle; block minimization and lower
semicontinuity is derived from convexity only in the finite-dimensional terminal layer.
Comparison points are separate data. After finding a joint cluster point, the
terminal argument fixes that point as center, proves joint convergence once,
and obtains the coordinate limits by projection. Private intermediate mathematical
conclusions are retained as proved consequences for source traceability.
-/
private structure ConvexOrbit (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] where
  f₁ : E₁ → ℝ
  f₂ : E₂ → ℝ
  A₁ : E₁ →L[ℝ] F
  A₂ : E₂ →L[ℝ] F
  b : F
  cf₁ : ConvexOn ℝ univ f₁
  cf₂ : ConvexOn ℝ univ f₂
  x₁ : ℕ → E₁
  x₂ : ℕ → E₂
  y : ℕ → F
  ρ : ℝ
  τ : ℝ
  hrho : 0 < ρ
  htau : 0 < τ ∧ τ < (1+√5)/2
  orbit : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y
private def Augmented_Lagrangian_Function (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (opt : ConvexOrbit E₁ E₂ F) (ρ : ℝ) : E₁ × E₂ × F → ℝ :=
  fun (x₁,x₂,y) => augmentedLagrangian
    (fun p : E₁ × E₂ => opt.f₁ p.1+opt.f₂ p.2)
    (fun p : E₁ × E₂ => opt.A₁ p.1+opt.A₂ p.2-opt.b)
    (toDualMap ℝ F y) ρ (x₁,x₂)

private theorem ConvexOrbit.lscf₁ [FiniteDimensional ℝ E₁] (p : ConvexOrbit E₁ E₂ F) : LowerSemicontinuous p.f₁ :=
  (continuousOn_univ.mp (p.cf₁.continuousOn isOpen_univ)).lowerSemicontinuous
private theorem ConvexOrbit.lscf₂ [FiniteDimensional ℝ E₂] (p : ConvexOrbit E₁ E₂ F) : LowerSemicontinuous p.f₂ :=
  (continuousOn_univ.mp (p.cf₂.continuousOn isOpen_univ)).lowerSemicontinuous
private theorem ConvexOrbit.itex₁ (p : ConvexOrbit E₁ E₂ F) : ∀ k, IsMinOn (fun u => Augmented_Lagrangian_Function E₁ E₂ F p p.ρ (u,p.x₂ k,p.y k)) univ (p.x₁ (k+1)) := by
    intro k u hu
    have hh := p.orbit.1 k hu
    change augmentedLagrangian p.f₁ (fun v => p.A₁ v+p.A₂ (p.x₂ k)-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1)) ≤
      augmentedLagrangian p.f₁ (fun v => p.A₁ v+p.A₂ (p.x₂ k)-p.b) (toDualMap ℝ F (p.y k)) p.ρ u at hh
    change augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1),p.x₂ k) ≤
      augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (u,p.x₂ k)
    dsimp only [Augmented_Lagrangian_Function,augmentedLagrangian] at hh ⊢
    linarith
private theorem ConvexOrbit.itex₂ (p : ConvexOrbit E₁ E₂ F) : ∀ k, IsMinOn (fun u => Augmented_Lagrangian_Function E₁ E₂ F p p.ρ (p.x₁ (k+1),u,p.y k)) univ (p.x₂ (k+1)) := by
    intro k u hu
    have hh := p.orbit.2.1 k hu
    change augmentedLagrangian p.f₂ (fun v => p.A₁ (p.x₁ (k+1))+p.A₂ v-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₂ (k+1)) ≤
      augmentedLagrangian p.f₂ (fun v => p.A₁ (p.x₁ (k+1))+p.A₂ v-p.b) (toDualMap ℝ F (p.y k)) p.ρ u at hh
    change augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1),p.x₂ (k+1)) ≤
      augmentedLagrangian (fun q : E₁ × E₂ => p.f₁ q.1+p.f₂ q.2)
      (fun q : E₁ × E₂ => p.A₁ q.1+p.A₂ q.2-p.b) (toDualMap ℝ F (p.y k)) p.ρ (p.x₁ (k+1),u)
    dsimp only [Augmented_Lagrangian_Function,augmentedLagrangian] at hh ⊢
    linarith
private theorem ConvexOrbit.itey (p : ConvexOrbit E₁ E₂ F) : ∀ k, p.y (k+1)=p.y k+(p.τ*p.ρ) • (p.A₁ (p.x₁ (k+1))+p.A₂ (p.x₂ (k+1))-p.b) := p.orbit.2.2
private abbrev SubderivAt := @innerProductSubdifferentialAt
private theorem SubderivAt_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → ℝ) (x : X) : SubderivAt f x = innerProductSubdifferentialAt f x := rfl
private structure Convex_KKT (x₁ : E₁) (x₂ : E₂) (y : F) (opt : ConvexOrbit E₁ E₂ F) : Prop where
  subgrad₁ : -(ContinuousLinearMap.adjoint opt.A₁) y ∈ SubderivAt opt.f₁ x₁
  subgrad₂ : -(ContinuousLinearMap.adjoint opt.A₂) y ∈ SubderivAt opt.f₂ x₂
  eq : opt.A₁ x₁ + opt.A₂ x₂ = opt.b
private theorem sourceLagrangian_eq (E₁ E₂ F : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (opt : ConvexOrbit E₁ E₂ F) (ρ : ℝ) (x₁ : E₁) (x₂ : E₂) (y : F) :
    Augmented_Lagrangian_Function E₁ E₂ F opt ρ (x₁,x₂,y)=
      opt.f₁ x₁+opt.f₂ x₂+inner ℝ y (opt.A₁ x₁+opt.A₂ x₂-opt.b)+ρ/2*‖opt.A₁ x₁+opt.A₂ x₂-opt.b‖^2 := by
  simp only [Augmented_Lagrangian_Function, augmentedLagrangian, toDualMap_apply_apply]
private theorem subgradientAt_mono {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {x y u v : X} (hu : u ∈ SubderivAt f x) (hv : v ∈ SubderivAt f y) :
    inner ℝ (u-v) (x-y) ≥ (0:ℝ) := by
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hu hv
  have hp : toDualMap ℝ X u ∈ subdifferentialWithinAt f univ x := by simpa only [subdifferentialWithinAt_univ] using hu
  have hq : toDualMap ℝ X v ∈ subdifferentialWithinAt f univ y := by simpa only [subdifferentialWithinAt_univ] using hv
  simpa only [ContinuousLinearMap.sub_apply,toDualMap_apply_apply,inner_sub_left] using
    subdifferentialWithinAt_monotone hp hq (mem_univ x) (mem_univ y)
private theorem inv_bounded₂ {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ X]
    (A : X →L[ℝ] Y) (h : Function.Injective A) : ∃ C > 0, ∀ x : X, ‖x‖ ≤ C*‖A x‖ := by
  obtain ⟨K,hK,hAnti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp h
  exact ⟨(K:ℝ),by exact_mod_cast hK,fun x => A.bound_of_antilipschitz hAnti x⟩
private theorem norm_comm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (x y : X) :
    ‖A (x-y)‖=‖A (y-x)‖ := by rw [map_sub,map_sub,norm_sub_rev]
private theorem Image_subgradient_closed {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {x g : ℕ → X} {a p : X}
    (hm : ∀ n, g n ∈ SubderivAt f (x n)) (hf : LowerSemicontinuous f)
    (hx : Tendsto x atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 p)) : p ∈ SubderivAt f a := by
  have hp := hx.prodMk_nhds (((toDualMap ℝ X).continuous.tendsto p).comp hg)
  have he := (isClosed_graph_subdifferentialWithinAt f univ hf).mem_of_tendsto hp
    (Eventually.of_forall (fun n => show (x n,toDualMap ℝ X (g n)) ∈
      {z : X × StrongDual ℝ X | z.2 ∈ subdifferentialWithinAt f univ z.1} from by
        change toDualMap ℝ X (g n) ∈ subdifferentialWithinAt f univ (x n)
        rw [subdifferentialWithinAt_univ, ←mem_innerProductSubdifferentialAt_iff]
        exact hm n))
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,←subdifferentialWithinAt_univ]
  exact he
variable (admm : ConvexOrbit E₁ E₂ F)

private structure KKTPoint where
   x₁ : E₁
   x₂ : E₂
   y : F
   h : Convex_KKT x₁ x₂ y admm

variable (admm_kkt : KKTPoint admm)

namespace Proof

variable {admm admm_kkt}

-- variable 

local notation "f₁" => admm.f₁
local notation "f₂" => admm.f₂
local notation "A₁" => admm.A₁
local notation "A₂" => admm.A₂
local notation "b" => admm.b
local notation "x₁" => admm.x₁
local notation "x₂" => admm.x₂
local notation "y" => admm.y
local notation "τ" => admm.τ
local notation "ρ" => admm.ρ

local notation "x₁'" => admm_kkt.x₁
local notation "x₂'" => admm_kkt.x₂
local notation "y'" => admm_kkt.y

local notation "A₁†" => ContinuousLinearMap.adjoint A₁
local notation "A₂†" => ContinuousLinearMap.adjoint A₂
local notation "⟪" a₁ ", " a₂ "⟫" => @inner ℝ _ _ a₁ a₂

private lemma Satisfaction_ofthekkt : Convex_KKT x₁' x₂' y' admm := admm_kkt.h

--误差变量

private def e₁  : ℕ → E₁ := fun n => (x₁ n) - x₁'

local notation "e₁" => ADMM.Proof.e₁ (admm := admm) (admm_kkt := admm_kkt)

private def e₂  : ℕ → E₂ := fun n => (x₂ n) - x₂'

local notation "e₂" => ADMM.Proof.e₂ (admm := admm) (admm_kkt := admm_kkt)

private def ey  : ℕ → F :=  fun n => (y  n) - y'

--辅助变量
--这里定义域需要是非0自然数
local notation "ey" => ADMM.Proof.ey (admm := admm) (admm_kkt := admm_kkt)

private def u : ℕ+ → E₁ :=
fun n => - A₁† (y n + (( 1 - τ) * ρ ) • (A₁ (e₁ n) + A₂ (e₂ n)) + ρ • (A₂ (x₂ ((n : ℕ) - 1) - x₂ n)))

local notation "u" => ADMM.Proof.u (admm := admm) (admm_kkt := admm_kkt)

private def v : ℕ → E₂ :=
fun n => - A₂† (y n + (( 1 - τ) * ρ ) • (A₁ (e₁ n) + A₂ (e₂ n)))

local notation "v" => ADMM.Proof.v (admm := admm) (admm_kkt := admm_kkt)

private def Ψ : ℕ → ℝ  := fun n => 1 / ( τ * ρ ) * ‖ey n‖^2 + ρ * ‖A₂ (e₂ n)‖ ^ 2

local notation "Ψ" => ADMM.Proof.Ψ (admm := admm) (admm_kkt := admm_kkt)

private def Φ : ℕ → ℝ  := fun n => (Ψ n) + ((max (1 - τ) (1 - 1 / τ)) * ρ ) * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^2

local notation "Φ" => ADMM.Proof.Φ (admm := admm) (admm_kkt := admm_kkt)

private def υ  : ℕ → F  :=
   fun n => (y n) + ((1 - τ) * ρ) • (A₁ (x₁ n) + A₂ (x₂ n) - b)

local notation "υ" => ADMM.Proof.υ (admm := admm)

private def M  : ℕ+ → ℝ  :=
   fun n => ((1 - τ) * ρ) * (inner ℝ (A₂ ((x₂ n) - (x₂ n.natPred))) (A₁ (x₁ n.natPred) + A₂ (x₂ n.natPred) - b))

local notation "M" => ADMM.Proof.M (admm := admm)

include admm in private lemma f₁_continuous [FiniteDimensional ℝ E₁] : ContinuousOn f₁ univ :=
   ConvexOn.continuousOn isOpen_univ admm.cf₁

include admm in private lemma f₂_continuous [FiniteDimensional ℝ E₂] : ContinuousOn f₂ univ :=
   ConvexOn.continuousOn isOpen_univ admm.cf₂

/- ADMMBlock proof stage. -/

include admm in private lemma ADMM_iter_process₁ : ∀ n : ℕ+ ,
      ( - A₁† (y (n - 1)) - ρ • (A₁† (A₁ (x₁ n) + A₂ (x₂ (n - 1)) - b))) ∈ SubderivAt f₁ (x₁ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hmin : IsMinOn (augmentedLagrangian f₁ (fun z => A₁ z - (b - A₂ (x₂ k)))
      (toDualMap ℝ F (y k)) ρ) univ (x₁ n) := by
    intro z hz
    have h : Augmented_Lagrangian_Function E₁ E₂ F admm ρ (x₁ (k+1), x₂ k, y k) ≤
        Augmented_Lagrangian_Function E₁ E₂ F admm ρ (z, x₂ k, y k) := admm.itex₁ k hz
    rw [hk] at h
    simp only [sourceLagrangian_eq] at h
    dsimp only [augmentedLagrangian]
    have heq : ∀ w, A₁ w - (b - A₂ (x₂ k)) = A₁ w + A₂ (x₂ k) - b := by intro w; abel
    simpa only [heq, toDualMap_apply_apply] using
      (show f₁ (x₁ n) + inner ℝ (y k) (A₁ (x₁ n) + A₂ (x₂ k) - b) +
        ρ / 2 * ‖A₁ (x₁ n) + A₂ (x₂ k) - b‖ ^ 2 ≤
        f₁ z + inner ℝ (y k) (A₁ z + A₂ (x₂ k) - b) + ρ / 2 * ‖A₁ z + A₂ (x₂ k) - b‖ ^ 2 by linarith)
  have hd := (isMinOn_augmentedLagrangian_iff_subgradient admm.cf₁ A₁
    (b - A₂ (x₂ k)) (toDualMap ℝ F (y k)) admm.hrho.le (x₁ n)).mp hmin
  rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff]
  convert hd using 1
  ext z
  simp [k, toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  ring

include admm in private lemma ADMM_iter_process₂ : ∀ n : ℕ+ ,
      (- A₂† (y (n - 1))- ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) -b))) ∈ SubderivAt f₂ (x₂ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hmin : IsMinOn (augmentedLagrangian f₂ (fun z => A₂ z - (b - A₁ (x₁ n)))
      (toDualMap ℝ F (y k)) ρ) univ (x₂ n) := by
    intro z hz
    have h : Augmented_Lagrangian_Function E₁ E₂ F admm ρ (x₁ (k+1), x₂ (k+1), y k) ≤
        Augmented_Lagrangian_Function E₁ E₂ F admm ρ (x₁ (k+1), z, y k) := admm.itex₂ k hz
    rw [hk] at h
    simp only [sourceLagrangian_eq] at h
    dsimp only [augmentedLagrangian]
    have heq : ∀ w, A₂ w - (b - A₁ (x₁ n)) = A₁ (x₁ n) + A₂ w - b := by intro w; abel
    simpa only [heq, toDualMap_apply_apply] using
      (show f₂ (x₂ n) + inner ℝ (y k) (A₁ (x₁ n) + A₂ (x₂ n) - b) +
        ρ / 2 * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 ≤
        f₂ z + inner ℝ (y k) (A₁ (x₁ n) + A₂ z - b) + ρ / 2 * ‖A₁ (x₁ n) + A₂ z - b‖ ^ 2 by linarith)
  have hd := (isMinOn_augmentedLagrangian_iff_subgradient admm.cf₂ A₂
    (b - A₁ (x₁ n)) (toDualMap ℝ F (y k)) admm.hrho.le (x₂ n)).mp hmin
  rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff]
  convert hd using 1
  ext z
  simp [k, toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  ring

include admm admm_kkt in private lemma u_inthesubgradient : ∀ n : ℕ+ , u n ∈ SubderivAt f₁ (x₁ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hy := admm.itey k
  rw [hk] at hy
  have h := (ADMM_iter_process₁ (admm := admm)) n
  have heq : u n = - A₁† (y k) - ρ • A₁† (A₁ (x₁ n) + A₂ (x₂ k) - b) := by
    dsimp only [ADMM.Proof.u, ADMM.Proof.e₁, ADMM.Proof.e₂]
    rw [hy, ← admm_kkt.h.eq]
    simp only [map_sub, map_add, map_smul]
    dsimp only [k]
    module
  rw [heq]
  exact h

include admm admm_kkt in private lemma v_inthesubgradient : ∀ n : ℕ+ , v n ∈ SubderivAt f₂ (x₂ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hy := admm.itey k
  rw [hk] at hy
  have h := (ADMM_iter_process₂ (admm := admm)) n
  have heq : v n = - A₂† (y k) - ρ • A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b) := by
    dsimp only [ADMM.Proof.v, ADMM.Proof.e₁, ADMM.Proof.e₂]
    rw [hy, ← admm_kkt.h.eq]
    simp only [map_sub, map_add, map_smul]
    dsimp only [k]
    module
  rw [heq]
  exact h

/- ADMMEnergy proof stage. -/

include admm in private lemma Φ_isdescending_eq1 : ∀ n , A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b
      = (1 / (τ * ρ)) • (y (n + 1) - y n):= by
   intro n
   rw [admm.itey n,add_comm (y n)]
   simp only [one_div, mul_inv_rev, add_sub_cancel_right]
   rw [smul_smul, mul_assoc]
   nth_rw 2 [← mul_assoc]
   have htau1 : τ⁻¹ * τ = 1:= by
      refine inv_mul_cancel₀ ?h
      linarith[admm.htau.1];
   have hrho1 : ρ⁻¹ * ρ = 1:= by
      refine inv_mul_cancel₀ ?h
      linarith[admm.hrho];
   rw [htau1 , one_mul, hrho1, one_smul]

include admm admm_kkt in private lemma Φ_isdescending_eq2 : ∀ n , (1 / (τ * ρ)) • (y (n + 1) - y n)
      = (1 / (τ * ρ)) • (ey (n + 1) - ey n):= by
   intro n
   calc
      _ = (1 / (τ * ρ)) • (y (n + 1) - y' + y' - y n) := by rw [sub_add, sub_self, sub_zero]
      _ = (1 / (τ * ρ)) • (y (n + 1) - y' - (y n - y')) := by simp only [one_div,
        mul_inv_rev, sub_add_cancel, sub_sub_sub_cancel_right]

include admm admm_kkt in private lemma Φ_isdescending_eq3  : ∀ n , A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b
      = A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)) := by
   intro n
   calc
      _ = A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - (A₁ x₁' + A₂ x₂') := by rw [Satisfaction_ofthekkt.eq]
      _ = A₁ (x₁ (n + 1)) - A₁ x₁' + (A₂ (x₂ (n + 1)) - A₂ x₂') :=
         add_sub_add_comm (A₁  (x₁ (n + 1))) (A₂ (x₂ (n + 1))) (A₁  x₁') (A₂ x₂')
      _ = A₁ ((x₁ (n + 1)) - x₁') + A₂ ((x₂ (n + 1)) - x₂') := by simp only [map_sub]
      _ = A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)) := by rw [ADMM.Proof.e₁, ADMM.Proof.e₂]

include admm admm_kkt in private lemma Φ_isdescending_eq3'  : ∀ n : ℕ+ , A₁ (x₁ n) + A₂ (x₂ n) - b = A₁ (e₁ n) + A₂ (e₂ n) := by
   intro n
   have := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n.natPred
   have h: n = n.natPred + 1 := by simp only [PNat.natPred_add_one]
   rw[← h] at this
   exact this

include admm admm_kkt in private lemma subgradientAt_mono_u  : ∀ n : ℕ+,
      (0 : ℝ) ≤ (inner ℝ (u (n) + A₁† y') (x₁ (n) - x₁')) := by
   intro n
   calc
      _= inner ℝ (u (n) - (- A₁† y')) (x₁ (n) - x₁') := by simp
      _≥ (0 : ℝ) := by
         apply subgradientAt_mono
         apply (u_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))
         exact admm_kkt.h.subgrad₁

include admm admm_kkt in private lemma subgradientAt_mono_v : ∀ n : ℕ+,
      (0 : ℝ) ≤ (inner ℝ (v (n) + A₂† y') (x₂ (n) - x₂')) := by
   intro n
   calc
      _= inner ℝ (v (n) - (- A₂† y')) (x₂ (n) - x₂') := by simp
      _≥ (0 : ℝ) := by
         apply subgradientAt_mono
         apply (v_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))
         exact admm_kkt.h.subgrad₂

include admm admm_kkt in private lemma expended_u_gt_zero : ∀ n, (0 : ℝ) ≤
      (inner ℝ ( -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))
      - (ρ • (A₂ (x₂ (n) - x₂ (n+1))))) (A₁ (e₁ (n + 1)))):= by
   intro n
   let Ae1 := A₁ (e₁ (n + 1))
   let e' := e₁ (n + 1)
   let block := -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))
   - (ρ • (A₂ (x₂ (n) - x₂ (n+1))))
   let u' := - A₁† (y (n + 1) + ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))
         + (ρ • (A₂ (x₂ (n) - x₂ (n+1)))))
   let x_diff := x₁ (n + 1) - x₁'
   let succ_n := Nat.toPNat' (n + 1)
   calc
      _= inner ℝ block Ae1 := by rfl
      _= inner ℝ (A₁† block) (e') := by rw [ContinuousLinearMap.adjoint_inner_left]
      _= inner ℝ (u' + A₁† y') (x_diff) := by
         let block₁ := y (n + 1) + ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))) + (ρ • (A₂ (x₂ (n) - x₂ (n+1))))
         have split_block : -block = block₁ - y' := by
            simp[block, block₁]
            have split_ey :  ey (n + 1) = (y (n + 1)) - y' := by rfl
            rw [split_ey]
            simp
            rw [sub_eq_add_neg,neg_sub (y' - y (n + 1)),add_comm,sub_eq_add_neg, neg_sub]
            rw [add_assoc,← smul_add,smul_sub]
            let A := ((1 - τ) * ρ) • ((A₁) (e₁ (n + 1)) + (A₂) (e₂ (n + 1)))
            let C := y (n + 1)
            let D := ρ • ((A₂) (x₂ n))
            let E := ρ • ((A₂) (x₂ (n + 1)))
            change A + (C - y' + (D - E)) = C + A + (D - E) - y'
            rw [← add_assoc,sub_eq_add_neg,← add_assoc,add_comm A C]
            rw [add_assoc,add_comm (-y') (D - E),← add_assoc,← sub_eq_add_neg]
         rw [← neg_neg block,split_block,neg_sub,A₁†.map_sub]
         have u'_eq : - A₁† block₁ = u' := by
            simp[u']
            rw [← A₁†.map_smul, ← A₁†.map_smul,smul_sub,← A₁†.map_smul, ← A₁†.map_smul]
            rw [← A₁†.map_sub,← A₁†.map_neg, ← A₁†.map_neg, ← A₁†.map_neg, ← A₁†.map_neg, ← A₁†.map_neg]
            rw [← A₁†.map_add, ← A₁†.map_add, ← A₁†.map_add]
            simp[block₁]
            rw [← smul_neg, neg_sub,smul_sub]
         have Aty'_eq : A₁† y' = A₁† y' := rfl
         rw [← u'_eq, Aty'_eq, add_comm, sub_eq_add_neg]
         simp[e', x_diff]
         rfl
      _= (inner ℝ (u (succ_n) + A₁† y') (x₁ (succ_n) - x₁')) := by rfl
      _≥ 0 := by apply (subgradientAt_mono_u (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma expended_v_gt_zero : ∀ n,
      (inner ℝ ( -ey (n + 1) - ((1 - τ) * ρ) • ((A₁ (e₁ (n + 1))) + (A₂ (e₂ (n + 1)))))
      (A₂ (e₂ (n + 1)))) ≥ (0 : ℝ) := by
   intro n
   let succ_n := Nat.toPNat' (n + 1)
   let ey' := ey (succ_n)
   let e₁' := e₁ (succ_n)
   let e₂' := e₂ (succ_n)
   let y_k_1 := y (succ_n)
   let v_k_1 := v (succ_n)
   let x_diff := x₂ (succ_n) - x₂'
   calc
   _ = inner ℝ ( -ey'- ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂')) (A₂ e₂') := by rfl
   _ = inner ℝ (A₂† (-ey'- ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂'))) (e₂') := by rw [ContinuousLinearMap.adjoint_inner_left]
   _ = inner ℝ (-A₂† (ey'+ ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂'))) (e₂') := by
      rw [sub_eq_add_neg,← neg_add,A₂†.map_neg]
   _ = inner ℝ (-A₂† (y_k_1 - y' + ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂'))) (e₂') := by
      have sub : ey' = y_k_1 - y' := by simp [ey', y_k_1] ;rfl
      rw [sub]
   _ = inner ℝ (-A₂† (y_k_1 + ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂')) + A₂† y') (e₂') := by
      rw [sub_eq_add_neg, add_comm y_k_1, add_assoc,A₂†.map_add]
      simp
   _ = inner ℝ (v_k_1 + A₂† y') x_diff := rfl
   _ ≥ (0 : ℝ) := by apply (subgradientAt_mono_v (admm := admm) (admm_kkt := admm_kkt))

private lemma starRingEnd_eq_R (x : ℝ) : (starRingEnd ℝ) x = x := rfl

include admm admm_kkt in private lemma expended_u_v_gt_zero : ∀ n , (inner ℝ (ey (n + 1)) (-(A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))))
      - (1 - τ) * ρ * ‖A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2
      + ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n + 1)))) ≥ 0 := by
   intro n
   let A_e_sum := (A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1))
   let A_x_sum := -A₂ (x₂ (n) - x₂ (n + 1))
   let ey' := ey (n + 1)
   let Ae1 := A₁ (e₁ (n + 1))
   let Ae2 := A₂ (e₂ (n + 1))
   calc
   _ = inner ℝ ey' (-(A_e_sum)) - (1 - τ) * ρ * (inner ℝ A_e_sum A_e_sum)
      + ρ * (inner ℝ (A_x_sum) (Ae1)) := by rw [real_inner_self_eq_norm_sq]
   _ = inner ℝ ey' (-(A_e_sum)) + inner ℝ (- ((1 - τ) * ρ) • A_e_sum) A_e_sum
      + ρ * (inner ℝ A_x_sum Ae1) := by rw [smul_left,starRingEnd_eq_R];ring
   _ = inner ℝ (-ey') A_e_sum + inner ℝ (- ((1 - τ) * ρ) • A_e_sum) A_e_sum
      + ρ * (inner ℝ A_x_sum Ae1) := by
      rw [inner_neg_right (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ)]
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) A_e_sum + ρ * (inner ℝ A_x_sum Ae1) := by
      rw [← add_left];ring_nf
      have sub: -ey' + (τ * ρ - ρ) • A_e_sum = -ey' - (-(τ * ρ) + ρ) • A_e_sum := by
         rw [← sub_eq_zero,sub_eq_add_neg]
         rw [sub_eq_add_neg (G := F) (-ey') ((-(τ * ρ) + ρ) • A_e_sum)]
         rw [← neg_one_smul (R := ℝ) (-ey' + -((-(τ * ρ) + ρ) • A_e_sum))]
         rw [smul_add (-1)  (-ey') (-((-(τ * ρ) + ρ) • A_e_sum))]
         rw [neg_smul_neg, neg_smul_neg,one_smul, one_smul]
         rw [add_assoc, add_comm, add_assoc,add_comm ey' ((-(τ * ρ) + ρ) • A_e_sum)]
         rw [add_assoc]
         rw [add_neg_cancel, add_zero]
         rw [← add_smul (τ * ρ - ρ) (-(τ * ρ) + ρ) (A_e_sum)]
         rw [add_comm (-(τ * ρ)) ρ, ← add_assoc]
         rw [sub_eq_add_neg, add_assoc (τ * ρ) (-ρ) ρ, add_comm (-ρ) ρ, add_neg_cancel, add_zero, add_neg_cancel, zero_smul]
      rw [sub]
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) (Ae1 + Ae2) + ρ * (inner ℝ A_x_sum Ae1) := by rfl
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) Ae1 + inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) Ae2
      + ρ * (inner ℝ A_x_sum Ae1) := by rw [inner_add_right]
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) Ae2
      + inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum + ρ • A_x_sum) Ae1 := by
      rw [inner_add_left,add_assoc]
      rw [inner_smul_left A_x_sum Ae1 ρ, starRingEnd_eq_R, add_comm];ring
   _ = (inner ℝ ( -ey (n + 1) - ((1 - τ) * ρ) • ((A₁ (e₁ (n + 1))) + (A₂ (e₂ (n + 1)))))
       (A₂ (e₂ (n + 1)))) +
       (inner ℝ ( -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))) - (ρ • (A₂ (x₂ (n) - x₂ (n+1)))))
       (A₁ (e₁ (n + 1)))) := by
         have sub : ρ • (A₂ (x₂ (n + 1)) - A₂ (x₂ (n))) = -1 • ρ • (A₂ (x₂ (n)) - A₂ (x₂ (n + 1))) := by
            rw [smul_comm,neg_one_smul,neg_sub]
         simp[ey', A_e_sum, Ae2, A_x_sum, Ae1]
         nth_rw 5 [sub_eq_add_neg]
         rw [← neg_one_smul (R := ℝ) (ρ • (A₂ (x₂ n) - A₂ (x₂ (n + 1)))),sub]
         simp only [Int.reduceNeg, neg_smul, one_smul]
   _ ≥ 0 := by
      apply add_nonneg
      apply (expended_v_gt_zero (admm := admm) (admm_kkt := admm_kkt))
      apply (expended_u_gt_zero (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma substitution1 : ∀ n , - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) = ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) ) := by
   intro n
   rw [neg_mul (ρ) (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))))]
   rw [← mul_neg]
   rw [← inner_neg_left (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))]
   rw [← map_neg A₂ (x₂ (n+1) - x₂ n)]
   rw [neg_sub (x₂ (n+1)) (x₂ n)]

include admm admm_kkt in private lemma substitution2 : ∀ n , A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b - A₂ (e₂ (n+1)) = A₁ (e₁ (n+1)) := by
   intro n
   have h := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n
   simp [h]

include admm admm_kkt in private lemma Φ_isdescending_inequ1 : ∀ n , 1/(τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      - (1-τ)*ρ*‖admm.A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
      -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0 := by
   intro n
   let pm1 := 1 / (τ * ρ)
   let pm2 := (1 - τ) * ρ
   have h1:  pm1 * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      = (inner ℝ (ey (n + 1)) (-((A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1))))) := by
      calc  pm1 * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
         _ = (inner ℝ (ey (n+1)) ( pm1 • ((ey n)-(ey (n+1))) )) := by
            rw [← real_inner_smul_right (ey (n+1)) ((ey n)-(ey (n+1))) pm1]
         _ = (inner ℝ (ey (n+1)) ( pm1 • -((ey (n+1))-(ey n)) )) := by
            rw [← neg_sub (ey (n+1)) (ey n)]
         _ = (inner ℝ (ey (n+1)) ( -(pm1 • ((ey (n+1))-(ey n))) )) := by
            rw [smul_neg]
         _ = (inner ℝ (ey (n+1)) ( -(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b) )) := by
            rw [← (Φ_isdescending_eq2 (admm := admm) (admm_kkt := admm_kkt)), ← (Φ_isdescending_eq1 (admm := admm))]
         _ = (inner ℝ (ey (n+1)) (-(A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))))) := by
            rw [(Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt))]
   have h2:  pm2*‖admm.A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 = pm2*‖admm.A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 := by
      rw [(Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt))]
   have h3: ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )
   =  ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n+1)))) := by
      calc ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )
         _ = ρ * (inner ℝ (- (A₂ (x₂ (n) - x₂ (n+1)))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) := by
            rw [← neg_sub (x₂ n) (x₂ (n+1))]
            rw [map_neg A₂ (x₂ (n) - x₂ (n+1))]
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) := by
            rw [inner_neg_left (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)]
            simp
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         + ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) ) := by
            rw [← (substitution1 (admm := admm) (admm_kkt := admm_kkt))]
            simp only [map_sub, neg_mul];rfl
         _ = ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) )
         - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) := by
            ring
         _ = ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₂ (e₂ (n+1)) - (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))):= by
            rw [← mul_sub]
            rw [← inner_sub_right (A₂ (x₂ (n) - x₂ (n+1))) (A₂ (e₂ (n+1))) ((A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))]
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b - A₂ (e₂ (n+1)))) := by
            rw [← neg_sub (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b) (A₂ (e₂ (n+1)))]
            rw [inner_neg_right]
            simp only [map_sub, mul_neg, neg_mul]
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (e₁ (n+1)))) := by
            rw [(substitution2 (admm := admm) (admm_kkt := admm_kkt))]
         _ = ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n+1)))) := by
            rw [neg_mul (ρ) (inner ℝ (A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n+1))))]
            rw [← mul_neg]
            rw [← inner_neg_left (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (e₁ (n+1)))]
   rw [h1,h2]
   have h4: (inner ℝ (ey (n + 1)) (-((A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1)))))
   - pm2*‖admm.A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 +
   (ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )) = (inner ℝ (ey (n + 1)) (-((A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1)))))
   - pm2*‖admm.A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 +
   ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) := by ring
   rw [← h4,h3]
   exact (expended_u_v_gt_zero (admm := admm) (admm_kkt := admm_kkt)) n

include admm admm_kkt in private lemma A'υ_inthesubgradient : ∀ n : ℕ+ , - (A₂†) (υ n) ∈ SubderivAt f₂ (x₂ n):= by
   intro n
   rw [ADMM.Proof.υ]
   have : v n = - A₂† (y n + (( 1 - τ) * ρ )•(A₁ (e₁ n) + A₂ (e₂ n))):= rfl
   rw[(Φ_isdescending_eq3' (admm := admm) (admm_kkt := admm_kkt)) , ← this]
   apply (v_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_isdescending_inequ2 :∀ n : ℕ+ ,
      inner ℝ ( - ( A₂† ( υ (n+1) - υ n ))) ((x₂ (n+1)) - (x₂ n)) ≥ ( 0 : ℝ ) := by
   intro n
   let A₂T := A₂†
   let A₂υn := - (A₂T ((υ) n))
   let A₂υn1 := - (A₂T ((υ) (n+1)))
   have h1 : A₂υn ∈ SubderivAt f₂ (x₂ n) := by apply (A'υ_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))
   have h2 : A₂υn1 ∈ SubderivAt f₂ (x₂ (n+1)) := by apply (A'υ_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) (n+1)
   have mono : inner ℝ (A₂υn1 - A₂υn) (x₂ (n+1) - x₂ n) ≥ (0:ℝ):= subgradientAt_mono h2 h1
   have h: -(A₂T ((υ (n+1)) - (υ n))) = A₂υn1 - A₂υn := by
      calc
         -(A₂T ((υ (n+1)) - (υ n))) = - (A₂T (υ (n+1)) - A₂T (υ n)) := by continuity
         _=  (A₂T ((υ) n)) - (A₂T ((υ) (n+1))) := by simp
         _= - (A₂T ((υ) (n+1))) - (-(A₂T ((υ) n))) := by rw [sub_neg_eq_add,add_comm (- (A₂T ((υ) (n+1)))),sub_eq_add_neg]
         _= A₂υn1 - A₂υn := by rfl
   rwa [h]

include admm admm_kkt in private lemma Φ_isdescending_inequ3 : ∀ n : ℕ+ ,
      ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) ≤ M (n+1) := by
   intro n
   let A₂_x_diff := A₂ (x₂ (n+1) - x₂ n)
   let r_n := A₁ (x₁ n) + A₂ (x₂ n) - b
   let r_n_1 := A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b
   let υ_diff := υ (n+1) - υ n
   let y_diff := y (n+1) - y n
   let x_diff := x₂ (n+1) - x₂ n
   let A₂T := A₂†
   have h: ρ * (inner ℝ A₂_x_diff r_n_1) =
      M (n+1) + inner ℝ υ_diff A₂_x_diff := by
         calc
         ρ * (inner ℝ A₂_x_diff r_n_1) =
         (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (τ * ρ) * (inner ℝ A₂_x_diff r_n_1) := by
            linarith
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff ((τ * ρ) • r_n_1)) := by
            rw [inner_smul_right]
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff y_diff) := by
            have : (τ * ρ) • r_n_1 = y_diff := by
               simp [r_n_1, y_diff]
               rw [(Φ_isdescending_eq1 (admm := admm)), ← mul_smul, mul_div, mul_one, div_self, one_smul]
               intro H
               rw [mul_eq_zero] at H
               rcases H with _ | _
               · linarith [admm.htau]
               · linarith [admm.hrho]
            rw [this]
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n) - (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n)
          + (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [sub_self ((1 - τ) * ρ * (inner ℝ A₂_x_diff r_n)), zero_add]
         _= M (n+1) - (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n)
          + (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [ADMM.Proof.M]; rfl
         _= (1 - τ) * ρ * ((inner ℝ A₂_x_diff r_n_1) - (inner ℝ A₂_x_diff r_n)) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            ring
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff (r_n_1 - r_n)) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [← inner_sub_right]
         _= inner ℝ A₂_x_diff (((1 - τ) * ρ) • (r_n_1 - r_n)) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [inner_smul_right]
         _= inner ℝ A₂_x_diff (υ_diff - y_diff) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            have : ((1 - τ) * ρ) • (r_n_1 - r_n) = υ_diff - y_diff := by
               rw [smul_sub]
               have h1: ((1 - τ) * ρ) • r_n_1 = υ (n+1) - y (n+1) := by
                  rw [ADMM.Proof.υ, add_sub_assoc, add_sub_left_comm, sub_self, add_zero]
               have h2: ((1 - τ) * ρ) • r_n = υ n - y n := by
                  rw [ADMM.Proof.υ, add_sub_assoc, add_sub_left_comm, sub_self, add_zero]
               rw [h1, h2, sub_sub_eq_add_sub, sub_add_comm, add_sub_assoc, sub_add_comm, sub_add]
            rw [this]
         _= M (n+1) + (inner ℝ A₂_x_diff υ_diff) := by
            rw [inner_sub_right]
            ring
         _= M (n+1) + (inner ℝ υ_diff A₂_x_diff) := by
            rw [real_inner_comm]
   have mono: (inner ℝ υ_diff A₂_x_diff) ≤ (0:ℝ) := by
      simp [υ_diff, A₂_x_diff]
      rw [← map_sub A₂]
      have : ((inner ℝ υ_diff  A₂_x_diff):ℝ) = ((inner ℝ (A₂T υ_diff) x_diff):ℝ) := by
         rw [ContinuousLinearMap.adjoint_inner_left]
      rw [this]
      apply neg_nonneg.1
      rw [← inner_neg_left]
      apply (Φ_isdescending_inequ2 (admm := admm) (admm_kkt := admm_kkt))
   linarith

include admm admm_kkt in private lemma Φ_isdescending_inequ4 : ∀ n : ℕ+, 1 / (τ * ρ) * (inner ℝ (ey (n + 1)) ((ey n) - (ey (n + 1))))
      - (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n + 1)
      - ρ * (inner ℝ (A₂ (x₂ (n + 1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0:= by
   intro n
   let a := 1/(τ*ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      - (1-τ)*ρ*‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
   let b0 := M (n+1)
   let c := ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )
   let d := ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
   have dleqb: d ≤ b0 := by apply (Φ_isdescending_inequ3 (admm := admm) (admm_kkt := admm_kkt))
   have h : a + d - c ≥ 0 := by apply (Φ_isdescending_inequ1 (admm := admm) (admm_kkt := admm_kkt))
   have : a + b0 - c ≥ 0 := by linarith
   exact this

private lemma inner_eq_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (a₁ a₂ : X) : inner ℝ a₁ a₂ = 1/2 * (‖a₁‖^2 + ‖a₂‖^2 - ‖a₁- a₂‖^2) := by
   rw [norm_sub_sq (𝕜 := ℝ) a₁ a₂];ring_nf;
   rfl

include admm admm_kkt in private lemma Φ_isdescending_eq2' :
      ∀ n , (τ * ρ) • (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b) = ey (n+1) - ey n:=by
   intro n
   rw [(Φ_isdescending_eq1 (admm := admm)), (Φ_isdescending_eq2 (admm := admm) (admm_kkt := admm_kkt))]
   simp only [one_div, mul_inv_rev]
   rw [smul_smul, mul_assoc]
   nth_rw 2 [← mul_assoc]
   rw [mul_inv_cancel₀, one_mul, mul_inv_cancel₀, one_smul]
   rcases admm.htau with ⟨h₁, _⟩
   apply ne_of_gt h₁
   apply ne_of_gt admm.hrho

include admm admm_kkt in private lemma energy_hypotheses  (n : ℕ+) :
    ey (n+1) - ey n = (τ * ρ) • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) ∧
    (0 ≤ inner ℝ (-ey (n+1) - ((1-τ)*ρ) • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) +
        ρ • (A₂ (e₂ (n+1)) - A₂ (e₂ n)))
        ((A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) - A₂ (e₂ (n+1))) +
      inner ℝ (-ey (n+1) - ((1-τ)*ρ) • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1)))) (A₂ (e₂ (n+1)))) ∧
    inner ℝ (ρ • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) -
      ((1-τ)*ρ) • (A₁ (e₁ n) + A₂ (e₂ n))) (A₂ (e₂ (n+1)) - A₂ (e₂ n)) ≤ 0 := by
  have hD : A₂ (e₂ (n+1)) - A₂ (e₂ n) = A₂ (x₂ (n+1) - x₂ n) := by
    simp only [ADMM.Proof.e₂, map_sub]
    module
  constructor
  · rw [← (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)]
    exact ((Φ_isdescending_eq2' (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)).symm
  constructor
  · have hu := (expended_u_gt_zero (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)
    have hv := (expended_v_gt_zero (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)
    have hback : A₂ (x₂ n - x₂ (n+1)) = -(A₂ (e₂ (n+1)) - A₂ (e₂ n)) := by
      rw [hD]; simp only [map_sub]; module
    rw [hback, smul_neg, sub_neg_eq_add] at hu
    simpa only [add_sub_cancel_right] using add_nonneg hu hv
  · have h := (Φ_isdescending_inequ3 (admm := admm) (admm_kkt := admm_kkt)) n
    have hM : M (n+1) = ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (e₁ n) + A₂ (e₂ n)) := by
      change ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) = _
      rw [(Φ_isdescending_eq3' (admm := admm) (admm_kkt := admm_kkt)) n]
    rw [hM, (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ), ← hD] at h
    simp only [inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (A₂ (e₂ (n+1)) - A₂ (e₂ n)) (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))),
      real_inner_comm (A₂ (e₂ (n+1)) - A₂ (e₂ n)) (A₁ (e₁ n) + A₂ (e₂ n))]
    linarith

include admm admm_kkt in private lemma Φ_isdescending_inequ5' : ∀ n : ℕ+,
      1 / (τ * ρ) * (‖ey n‖^2 - ‖ey (n+1)‖^2) - (2 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * (M (n+1)) - ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 - ρ * ‖A₂ (e₂ (n+1))‖^2 + ρ * ‖A₂ (e₂ n)‖ ^ 2
      = 2 * (1 / (τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1)))) -
      (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + M (n+1) - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))))) := by
   intro n
   have h₄'' : ‖A₂ (x₂') - A₂ (x₂ n)‖ = ‖- (A₂ (x₂ n) - A₂ (x₂'))‖ := by simp only [neg_sub]
   have h₄' : ‖A₂ (x₂ (n+1) - x₂ n) - A₂ (e₂ (n+1))‖ = ‖A₂ (e₂ n)‖ := by rw [ADMM.Proof.e₂]; rw[ADMM.Proof.e₂]; simp only [map_sub,sub_sub_sub_cancel_left]; rw [h₄'', norm_neg]
   have h₆ : ‖ey (n+1) - ey n‖ = (τ * ρ) * ‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖
      := by rw [←(Φ_isdescending_eq2' (admm := admm) (admm_kkt := admm_kkt)), norm_smul]; simp only [norm_mul, Real.norm_eq_abs,mul_eq_mul_right_iff, norm_eq_zero]
            left
            have h1: τ ≥ 0 := by rcases admm.htau with ⟨h₁, _⟩; apply le_of_lt h₁
            have h2: ρ ≥ 0 := by apply le_of_lt admm.hrho
            have h3: |τ| = τ := by apply abs_eq_self.mpr h1
            have h4: |ρ| = ρ := by apply abs_eq_self.mpr h2
            rw [h3, h4]
   symm
   calc 2 * (1/(τ*ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1)))) - (1-τ)*ρ*‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n+1) - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))))
      _ = 2 / (τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 2 * ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))) := by ring
      _ = 2 / (τ * ρ) * (1 / 2 * (‖ey (n+1)‖^2 + ‖ey n‖^2 - ‖ey (n+1) - ey n‖^2)-‖ey (n+1)‖^2)
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 2 * ρ * ( 1 / 2 * (‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (x₂ (n+1) - x₂ n) - A₂ (e₂ (n+1))‖^2))
      := by nth_rw 2 [inner_eq_norm]; rw [inner_sub_right]; rw [inner_eq_norm, real_inner_self_eq_norm_sq]
      _ = 2 / (τ * ρ) * (1 / 2 * (‖ey n‖^2 - ‖ey (n+1) - ey n‖^2-‖ey (n+1)‖^2))
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 2 * ρ * ( 1 / 2 * (‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by rw [h₄']; ring_nf
      _ = 1 / (τ * ρ) * ((‖ey n‖^2 - ((τ * ρ) * ‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖)^2-‖ey (n+1)‖^2))
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 1 * ρ * ((‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by rw [h₆]; ring_nf
      _ = 1 / (τ * ρ) * ((‖ey n‖^2 -‖ey (n+1)‖^2)) - 1 / (τ * ρ) * (τ * ρ) ^ 2 * (‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖)^2
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 1 * ρ * ((‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by ring
      _ = 1 / (τ * ρ) * ((‖ey n‖^2 -‖ey (n+1)‖^2)) - (τ * ρ) * (‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖)^2
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 1 * ρ * ((‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by nth_rw 2 [div_eq_mul_inv]; rw [one_mul]; nth_rw 3 [pow_two]; simp
            left; rw [mul_assoc]
            nth_rw 2 [← mul_assoc]
            nth_rw 2 [← mul_assoc]
            nth_rw 2 [← mul_assoc]
            rw [inv_mul_cancel₀, one_mul]
            repeat rw [← mul_assoc]
            rw [inv_mul_cancel₀, one_mul]
            apply ne_of_gt admm.hrho
            rcases admm.htau with ⟨h₁, _⟩
            apply ne_of_gt h₁
      _ = 1/(τ*ρ) * (‖ey n‖^2 - ‖ey (n+1)‖^2)
      - (2-τ)*ρ*‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2*(M (n+1))
      -ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2
      -ρ * ‖A₂ (e₂ (n+1))‖^2
      +ρ * ‖A₂ (e₂ n)‖^2
      := by ring_nf

include admm admm_kkt in private lemma Φ_isdescending_inequ5 : ∀ n : ℕ+ , 1 / (τ * ρ) * (‖ey n‖ ^ 2 - ‖ey (n+1)‖ ^ 2)
      - (2 - τ) * ρ * ‖A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b‖ ^ 2 + 2 * M (n+1)
      - ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 - ρ * ‖A₂ (e₂ (n+1))‖^2 + ρ * ‖A₂ (e₂ n)‖^2 ≥ 0:= by
   intro n
   have hh := (energy_hypotheses (admm := admm) (admm_kkt := admm_kkt)) n
   have h := _root_.ADMM.energy_lower_bound (mul_ne_zero admm.htau.1.ne' admm.hrho.ne')
     (ey n) (ey (n+1)) (A₂ (e₂ n)) (A₂ (e₂ (n+1)))
     (A₁ (e₁ n) + A₂ (e₂ n)) (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) hh.1 hh.2.1 hh.2.2
   have hD : A₂ (e₂ (n+1)) - A₂ (e₂ n) = A₂ (x₂ (n+1) - x₂ n) := by
     simp only [ADMM.Proof.e₂, map_sub]; module
   have hM : M (n+1) = ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (e₁ n) + A₂ (e₂ n)) := by
     change ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) = _
     rw [(Φ_isdescending_eq3' (admm := admm) (admm_kkt := admm_kkt)) n]
   rw [hD] at h
   rw [hM, (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)]
   simp only [div_eq_mul_inv, one_mul] at h ⊢
   linarith

private lemma basic_inequ₁' (n : ℕ+) : 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b)
      ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 := by
   have norm_abs:
      ‖A₂ (x₂ n - x₂ (n+1))‖^2 = ‖A₂ (x₂ (n+1) - x₂ (n))‖^2:= by
      rw[← norm_neg]
      have : -(A₂ (x₂ n - x₂ (n+1))) = A₂ (x₂ (n+1) - x₂ (n)) := by continuity
      rw [this]
   rw [←sub_nonneg];
   have : ‖A₂ (x₂ n - x₂ (n+1))‖^2
      + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2 - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ (n))) (A₁ (x₁ n) + A₂ (x₂ n) - b)
      = ‖A₂ (x₂ n - x₂ (n+1))‖^2 - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ (n))) (A₁ (x₁ n) + A₂ (x₂ n) - b) + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2
      := by ring_nf
   rw [this, norm_abs, ← norm_sub_sq_real]
   apply pow_two_nonneg

include admm in private lemma M_le  (n : ℕ+)(htau : 0 < τ ∧ τ ≤ 1 ): 2 * M (n + 1) ≤ (1 - τ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖^2
      + (1 - τ) * ρ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2 := by
   have : (1 - τ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
         + (1 - τ) * ρ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2
         = (1 - τ) * ρ * (‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
         + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 ) := by ring
   rw [this]
   have : 2 * M (n + 1) =  (1 - τ) * ρ * ( 2 * inner ℝ (A₂ (x₂ (n + 1) - x₂ (n)))
         (A₁ (x₁ n) + A₂ (x₂ n) - b) ) := by
      dsimp [ADMM.Proof.M]
      have : (n + 1).natPred = n := rfl
      simp only [this]
      ring_nf
   rw [this]
   apply mul_le_mul_of_nonneg_left (basic_inequ₁' n)
   have : 0 ≤ 1 - τ := by linarith [htau.1]
   apply mul_nonneg
   · exact this
   linarith [admm.hrho]

include admm in private lemma τ_segment  : (0 < τ ∧ τ ≤ 1) ∨ τ > 1 := by
   rcases admm.htau with ⟨h1, _⟩
   by_cases h: τ ≤ 1
   ·  left;exact ⟨h1, h⟩
   ·  right;linarith

include admm in private lemma τ_min1_1  (h: 0 < τ ∧ τ ≤ 1) : min τ (1 + τ - τ ^ 2) = τ := by
   rcases h with ⟨h1, h2⟩
   apply min_eq_left
   have h3: τ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg h1.le (sub_nonneg.mpr h2)]
   linarith

include admm in private lemma τ_min1_2  (h: τ > 1 ) : min τ (1 + τ - τ ^ 2) = 1 + τ - τ ^ 2 := by
   apply min_eq_right
   have : 1 < τ ^ 2 := by
      nlinarith [sq_nonneg (τ - 1)]
   linarith

include admm in private lemma τ_min2_1  (h: 0 < τ ∧ τ ≤ 1) : min 1 (1 + 1 / τ - τ ) = 1 := by
   rcases h with ⟨h1, h2⟩
   apply min_eq_left
   have h3: τ ≤ 1 / τ :=
   calc
      _ ≤ 1 := h2
      _ ≤ 1 / τ := by
         apply one_le_one_div h1 h2
   linarith

include admm in private lemma τ_min2_2  (h: τ > 1 ) : min 1 (1 + 1 / τ - τ ) = 1 + 1 / τ - τ  := by
   apply min_eq_right
   have : τ > 1 / τ :=
   calc
      _ > 1 := h
      _ > 1 / τ := by
         simpa only [one_div] using (inv_lt_one₀ (show 0 < τ by linarith)).mpr h
   linarith

include admm in private lemma τ_min3_1  (h: 0 < τ ∧ τ ≤ 1) : max (1 - τ) (1 - 1 / τ) = 1 - τ := by
   rcases h with ⟨h1, h2⟩
   apply max_eq_left
   have h3: τ ≤ 1 / τ :=
   calc
      _ ≤ 1 := h2
      _ ≤ 1 / τ := by
         apply one_le_one_div h1 h2
   linarith

include admm in private lemma τ_min3_2  (h: τ > 1) : max (1 - τ) (1 - 1 / τ) = 1 - 1 / τ  := by
   apply max_eq_right
   have : τ > 1 / τ :=
   calc
      _ > 1 := h
      _ > 1 / τ := by
         simpa only [one_div] using (inv_lt_one₀ (show 0 < τ by linarith)).mpr h
   linarith

include admm admm_kkt in private lemma Φ_isdescending : ∀ n : ℕ+, (Φ n ) - (Φ (n + 1) ) ≥ (min τ (1 + τ - τ ^ 2) )* ρ
      * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 + (min 1 (1 + 1 / τ - τ )) * ρ *
      ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 :=by

   intro n
   have hh := (energy_hypotheses (admm := admm) (admm_kkt := admm_kkt)) n
   have h := _root_.ADMM.potential_descent admm.hrho admm.htau.1
     (ey n) (ey (n+1)) (A₂ (e₂ n)) (A₂ (e₂ (n+1)))
     (A₁ (e₁ n) + A₂ (e₂ n)) (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) hh.1 hh.2.1 hh.2.2
   have hD : A₂ (e₂ (n+1)) - A₂ (e₂ n) = A₂ (x₂ (n+1) - x₂ n) := by
     simp only [ADMM.Proof.e₂, map_sub]; module
   have hn : ‖A₂ (x₂ n - x₂ (n+1))‖ = ‖A₂ (e₂ (n+1)) - A₂ (e₂ n)‖ := by
     rw [hD]; simp only [map_sub]; exact norm_sub_rev _ _
   rw [hn]
   simpa only [ADMM.Proof.Φ, ADMM.Proof.Ψ, one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using h

include admm admm_kkt in private lemma Φ_isdescending_inequ6  (htau : 0 < τ ∧ τ ≤ 1 ): ∀ n : ℕ+,
      1 / (τ * ρ) * ‖ey n‖^2 + ρ * ‖A₂ (e₂ n)‖^2 + (1 - τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2
      - (1 / (τ * ρ) * ‖ey (n+1)‖^2 + ρ * ‖A₂ (e₂ (n+1))‖ ^ 2
      + (1 -τ ) * ρ * ‖A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖ ^ 2)
      ≥ ρ * ‖A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b‖ ^ 2 + τ * ρ * ‖A₂ (x₂ (n + 1) - x₂ n)‖^2 := by
   intro n
   have h := (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt)) n
   simp only [ADMM.Proof.Φ, ADMM.Proof.Ψ,
     τ_min1_1 (admm := admm) htau, τ_min2_1 (admm := admm) htau,
     τ_min3_1 (admm := admm) htau, one_mul] at h
   have hr := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n
   have hn := norm_comm A₂ (x₂ n) (x₂ (n+1))
   rw [hr, ←hn]
   linarith only [h]

private lemma basic_inequ₂ (n : ℕ+) : - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b)
      ≤ τ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 + 1 / τ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 := by
   have hc := real_inner_le_norm (-(A₂ (x₂ (n+1) - x₂ n)))
      (A₁ (x₁ n) + A₂ (x₂ n) - b)
   simp only [inner_neg_left, norm_neg] at hc
   have hy := two_mul_le_add_mul_sq (a := ‖A₂ (x₂ (n+1) - x₂ n)‖)
      («b» := ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖) admm.htau.1
   simp only [one_div]
   linarith

include admm admm_kkt in private lemma Φ_isdescending_inequ7  (htau : 1 < τ ): ∀ n : ℕ+, 1 / (τ * ρ) * ‖ey n‖ ^ 2 + ρ * ‖A₂ (e₂ n)‖ ^ 2
      + (1 - 1 / τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖^2 -
      (1 / (τ * ρ) * ‖ey (n + 1)‖^ 2 + ρ * ‖A₂ (e₂ (n + 1))‖^2
      + (1 - 1 / τ) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖^2)
      ≥ (1 + 1 / τ - τ) * ρ * ‖A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b‖^2
      + (1 + τ - τ ^ 2) * ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 := by
   intro n
   have h := (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt)) n
   simp only [ADMM.Proof.Φ, ADMM.Proof.Ψ,
     τ_min1_2 (admm := admm) htau, τ_min2_2 (admm := admm) htau,
     τ_min3_2 (admm := admm) htau, one_mul] at h
   have hr := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n
   have hn := norm_comm A₂ (x₂ n) (x₂ (n+1))
   rw [hr, ←hn]
   linarith only [h]

/- ADMMAsymptotic proof stage. -/

include admm in private lemma nonneg_prime : 1 + τ - τ ^ 2 > 0 := by
  have ht := admm.htau.1
  have hu := admm.htau.2
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have hprod := mul_pos (show 0 < (1 + Real.sqrt 5) / 2 - τ by linarith)
    (show 0 < (1 + Real.sqrt 5) / 2 + τ - 1 by linarith)
  nlinarith

include admm admm_kkt in private lemma nonneg₁ : min τ (1 + τ - τ ^ 2) > 0 := by
   rcases admm.htau with ⟨h1, _⟩
   have h2 : 1 + τ - τ ^ 2 > 0 := (nonneg_prime (admm := admm))
   apply lt_min h1 h2

include admm admm_kkt in private lemma nonneg₂ : min 1 (1 + 1 / τ - τ) > 0 := by
  apply lt_min one_pos
  have heq : 1 + 1 / τ - τ = (1 + τ - τ ^ 2) / τ := by
    field_simp [admm.htau.1.ne']; ring
  rw [heq]
  exact div_pos (nonneg_prime (admm := admm)) admm.htau.1

include admm admm_kkt in private lemma Φ₁_nonneg :
∀ n : ℕ+ , 0 ≤ (min τ (1 + τ - τ ^ 2) ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 := by
   intro n
   have ha: 0 < (min τ (1 + τ - τ ^ 2) ) * ρ := by
      apply mul_pos (nonneg₁ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho
   have ha': 0 ≤ (min τ (1 + τ - τ ^ 2) ) * ρ := by apply le_of_lt ha
   have hb: 0 ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 := by apply sq_nonneg
   apply mul_nonneg ha' hb

include admm admm_kkt in private lemma Φ₂_nonneg :
∀ n : ℕ+ ,  0 ≤ (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 := by
   intro n
   have ha: 0 < (min 1 (1 + 1 / τ - τ )) * ρ := by
      apply mul_pos (nonneg₂ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho
   have ha': 0 ≤ (min 1 (1 + 1 / τ - τ )) * ρ := by apply le_of_lt ha
   have hb: 0 ≤ ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 := by apply sq_nonneg
   apply mul_nonneg ha' hb

include admm admm_kkt in private lemma big_is_ge_zero : ∀ n : ℕ+,
(min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
+ (min 1 (1 + 1 / τ - τ)) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2
≥ 0 := by
   intro n
   have h1 :=(Φ₁_nonneg (admm := admm) (admm_kkt := admm_kkt)) n
   have h2 :=(Φ₂_nonneg (admm := admm) (admm_kkt := admm_kkt)) n
   apply add_nonneg h1 h2

include admm admm_kkt in private lemma Φ_is_monotone : ∀ n : ℕ+, Φ n ≥ Φ (n+1) := by
   intro n
   let c := (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
          + (min 1 (1 + 1 / τ - τ)) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2
   have h : c ≥ 0 := by apply (big_is_ge_zero (admm := admm) (admm_kkt := admm_kkt))
   have h' : (Φ n) - (Φ (n + 1)) ≥ 0 := by
      calc
         _ ≥ c := by apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))
         _ ≥ 0 := by apply h
   linarith [h']

include admm in private lemma nonneg₃ : max (1 - τ) (1 - 1 / τ) ≥ 0 := by
  rcases le_or_gt τ 1 with hs | hs
  · exact le_trans (sub_nonneg.mpr hs) (le_max_left _ _)
  · have hi : τ⁻¹ ≤ 1 := (inv_le_one₀ admm.htau.1).mpr hs.le
    exact le_trans (by simpa only [one_div] using sub_nonneg.mpr hi) (le_max_right _ _)

include admm admm_kkt in
/-- The nonnegative potential controls its multiplier and second-image components.
The estimate is shared at each explicitly supplied center. -/
private theorem potential_component_bounds (n : ℕ) :
    0 ≤ Φ n ∧ (1/(τ*ρ))*‖ey n‖^2 ≤ Φ n ∧ ρ*‖A₂ (e₂ n)‖^2 ≤ Φ n := by
  have hy : 0 ≤ (1/(τ*ρ))*‖ey n‖^2 :=
    mul_nonneg (div_nonneg zero_le_one (mul_pos admm.htau.1 admm.hrho).le) (sq_nonneg _)
  have hz : 0 ≤ ρ*‖A₂ (e₂ n)‖^2 := mul_nonneg admm.hrho.le (sq_nonneg _)
  have hr : 0 ≤ max (1-τ) (1-1/τ)*ρ*‖A₁ (e₁ n)+A₂ (e₂ n)‖^2 :=
    mul_nonneg (mul_nonneg (nonneg₃ (admm := admm)) admm.hrho.le) (sq_nonneg _)
  dsimp only [ADMM.Proof.Φ, ADMM.Proof.Ψ]
  exact ⟨by linarith only [hy,hz,hr],by linarith only [hy,hz,hr],by linarith only [hy,hz,hr]⟩

include admm admm_kkt in private lemma Φ_is_nonneg : ∀ n : ℕ , Φ n ≥ 0 := by
   intro n
   exact (potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n).1

include admm admm_kkt in private lemma Φ_sub_nonneg : ∀ n : ℕ+ , 0 ≤ (Φ n) - (Φ (n + 1)) := by
   intro n
   have h := (big_is_ge_zero (admm := admm) (admm_kkt := admm_kkt)) n
   apply le_trans
   · apply h
   · apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_Summable₁'  :
      ∃ (c : ℝ) , ∀ (n : ℕ), ∑ i ∈ Finset.range n, ((Φ i.succ ) - (Φ (i.succ + 1))) ≤ c := by
  refine ⟨Φ 1, fun n => ?_⟩
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_sub' (f := fun i => Φ (i+1))]
  exact sub_le_self _ ((Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1))

include admm admm_kkt in private lemma Φ_isSummable  : Summable (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) := by
   rcases (Φ_Summable₁' (admm := admm) (admm_kkt := admm_kkt))  with ⟨c , hn⟩
   apply summable_of_sum_range_le (c:=c)
   intro n
   have :n + 1 > 0 := by linarith
   apply (Φ_sub_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n + 1).toPNat'
   exact hn

private theorem summable_of_nonneg_of_le {β : Type*} {f : β → ℝ} {g : β → ℝ}
(hg : ∀ (n : β), 0 ≤ g n) (hgf : ∀ (n : β), g n ≤ f n) (hf : Summable f) :
Summable g:=by
  exact Summable.of_nonneg_of_le hg hgf hf

include admm admm_kkt in private lemma Φ_inequ₁  (m : ℕ+):
      (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2 ≤ Φ m - Φ (m + 1) := by
   calc (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2
      _≤ (min τ (1 + τ - τ ^ 2) )* ρ * ‖A₂ ((x₂ m )- x₂ (m + 1))‖ ^ 2
       + (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m + 1)) + A₂ (e₂ (m + 1))‖ ^ 2:=by
         simp only [one_div, le_add_iff_nonneg_left]
         exact (Φ₁_nonneg (admm := admm) (admm_kkt := admm_kkt)) m
      _≤ Φ m - Φ (m + 1) := by apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Summable₁'  :
      ∀ (n : ℕ), (fun n => (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (n+2)) + A₂ (e₂ (n+2))‖^2)  n
      ≤ (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) n :=by
   intro n
   simp only
   let m := (n+1).toPNat'
   show (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2 ≤ Φ m - Φ (m + 1)
   apply (Φ_inequ₁ (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Summable₁  : Summable (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖^2) :=by
   let φn := fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2
   let φnsucc := fun n => (φn (n+2))
   show Summable φn
   rw[← summable_nat_add_iff 2]
   show Summable (fun n => φnsucc n)
   have φn_ge_zero': ∀ n , (min 1 (1 + 1 / τ - τ )) * ρ * φnsucc n ≥ 0 :=by
      intro n
      apply (Φ₂_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1).toPNat'
   have h : (min 1 (1 + 1 / τ - τ )) * ρ ≠ 0 := by
      linarith [mul_pos (nonneg₂ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho]
   rw[← summable_mul_left_iff h]
   exact Real.summable_of_nonneg_of_le_sub
     (V := fun n => Φ (n+1)) (L := 0) (fun n => (Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1))
     φn_ge_zero' (Summable₁' (admm := admm) (admm_kkt := admm_kkt)) 

include admm admm_kkt in private lemma  Φ_inequ₂  (m : ℕ+) :
      (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2 ≤ Φ m - Φ (m + 1) := by
   calc (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2
      _≤ (min τ (1 + τ - τ ^ 2) )* ρ * ‖A₂ ((x₂ m )- x₂ (m + 1))‖ ^ 2
       + (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m + 1)) + A₂ (e₂ (m + 1))‖ ^ 2:=by
         rw[norm_comm A₂ (x₂ (m + 1)) (x₂ m)]
         simp only [map_sub, le_add_iff_nonneg_right]
         exact (Φ₂_nonneg (admm := admm) (admm_kkt := admm_kkt)) m
      _≤ Φ m - Φ (m + 1) := by apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Summable₂'  :
      ∀ (n : ℕ), (fun n =>(min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (n + 1+ 1) - x₂ (n+1))‖^2) n
      ≤ (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) n :=by
   intro n
   simp only
   let m := (n+1).toPNat'
   show (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2 ≤ Φ m - Φ (m + 1)
   apply (Φ_inequ₂ (admm := admm) (admm_kkt := admm_kkt))

-- variable 

include admm admm_kkt in private lemma Summable₂ : Summable (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖^2) :=by
   let φn := fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖^2
   let φnsucc := fun n => (φn (n+1))
   show Summable φn
   rw[← summable_nat_add_iff 1]
   show Summable (fun n => φnsucc n)
   have φn_ge_zero : ∀ n ,(min τ (1 + τ - τ ^ 2) )* ρ * φnsucc n ≥ 0 :=by
      intro n
      simp only [φnsucc , φn]
      rw[norm_comm A₂ (x₂ (n + 1 + 1)) (x₂ (n + 1))]
      apply (Φ₁_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1).toPNat'
   have h : (min τ (1 + τ - τ ^ 2)) * ρ ≠ 0 := by
      linarith [mul_pos (nonneg₁ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho]
   rw[← summable_mul_left_iff h]
   exact Real.summable_of_nonneg_of_le_sub
     (V := fun n => Φ (n+1)) (L := 0) (fun n => (Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1))
     φn_ge_zero (Summable₂' (admm := admm) (admm_kkt := admm_kkt)) 

include admm admm_kkt in private lemma square_converge_zero₁   (h : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2)  atTop (𝓝 0)) :
   Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => √((‖A₁ (e₁ n) + A₂ (e₂ n)‖)^2))  atTop (𝓝 √0) := by apply Filter.Tendsto.sqrt h
   rw [Real.sqrt_zero] at this; simp at this; exact this

-- ‖A₁ (e₁ n) + A₂ (e₂ n)‖ → 0

include admm admm_kkt in private lemma converge_zero₁  : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2)  atTop (𝓝 0) := by apply Summable.tendsto_atTop_zero (Summable₁ (admm := admm) (admm_kkt := admm_kkt))
   apply (square_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt)) this

-- ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ → 0

include admm admm_kkt in private lemma converge_zero₂  : Tendsto (fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖)  atTop (𝓝 0) := by
   have eq : (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖) = (fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖) := by
      funext n
      have : A₁ (e₁ n) + A₂ (e₂ n) = A₁ (x₁ n) + A₂ (x₂ n) - b := by
         rw [ADMM.Proof.e₁, ADMM.Proof.e₂]; simp
         calc
            _ = A₁ (x₁ n) + A₂ (x₂ n) - ((A₁ x₁') + (A₂ x₂')) := by rw [sub_add_sub_comm]
            _ = A₁ (x₁ n) + A₂ (x₂ n) - b + b - ((A₁ x₁') + (A₂ x₂')) := by rw [sub_add_cancel]
            _ = A₁ (x₁ n) + A₂ (x₂ n) - b := by rw [Satisfaction_ofthekkt.eq]; simp
      rw [this]
   rw [← eq]
   exact (converge_zero₁ (admm := admm) (admm_kkt := admm_kkt))

-- with the square norm of A₂ (x₂ (n + 1) - x₂ n) → 0, we can infer that the norm of A₂ (x₂ (n + 1) - x₂ n) also → 0

include admm in private lemma square_converge_zero₃  (h : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2)  atTop (𝓝 0)) :
   Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => √((‖A₂ (x₂ (n + 1) - x₂ n)‖)^2))  atTop (𝓝 √0) := by apply Filter.Tendsto.sqrt h
   rw [Real.sqrt_zero] at this; simp [Real.sqrt_sq] at this; simp; exact this

-- the norm of A₂ (x₂ (n + 1) - x₂ n) → 0

include admm admm_kkt in private lemma converge_zero₃   : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2)  atTop (𝓝 0) := by
      apply Summable.tendsto_atTop_zero (Summable₂ (admm := admm) (admm_kkt := admm_kkt))
   apply (square_converge_zero₃ (admm := admm)) this

-- A₁ (e₁ n) + A₂ (e₂ n) → 0 (Note that this lemma is without the norm)

include admm admm_kkt in private lemma Seq_converge_zero₁  : Tendsto (fun n => A₁ (e₁ n) + A₂ (e₂ n))  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 (converge_zero₁ (admm := admm) (admm_kkt := admm_kkt))

-- A₁ (x₁ n) + A₂ (x₂ n) - b → 0

include admm admm_kkt in private lemma Seq_converge_zero₂  : Tendsto (fun n => A₁ (x₁ n) + A₂ (x₂ n) - b)  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 (converge_zero₂ (admm := admm) (admm_kkt := admm_kkt))

-- A₂ (x₂ (n + 1) - x₂ n) → 0

include admm admm_kkt in private lemma Seq_converge_zero₃  : Tendsto (fun n => A₂ (x₂ (n + 1) - x₂ n))  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 (converge_zero₃ (admm := admm) (admm_kkt := admm_kkt))

-- A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)) → 0

/- ADMMBounded proof stage. -/

private lemma inSet {X : Type*} ( f : ℕ → X ) : ∀ n : ℕ , f n ∈ range f := by
   intro n;use n

include admm admm_kkt in private lemma Φ_bd_above : ∃ C : ℝ, ∀ n : ℕ, Φ n < C := by
   let C := Max.max ((Φ 0) + 1) ((Φ 1) + 1); use C; intro n
   induction' n with k h
   ·  have : Φ 0 < (Φ 0) + 1 := by linarith
      apply lt_max_iff.2
      left; exact this
   ·  by_cases hh : k = 0
      ·  rw [hh,zero_add]
         apply lt_max_iff.2
         right; linarith
      ·  push Not at hh
         have k_pos : k > 0 := by apply Nat.pos_of_ne_zero hh
         have : (Φ) (k.toPNat k_pos) ≥ (Φ) ((k.toPNat k_pos ) + 1) := by
            apply (Φ_is_monotone (admm := admm) (admm_kkt := admm_kkt))
         have h' : Φ (k.toPNat k_pos) < C := by apply h
         show Φ ((k.toPNat k_pos) + 1) < C
         linarith

include admm admm_kkt in private lemma Φ_isBounded'  : ∃ (r : ℝ), (range Φ) ⊆ ball 0 r := by
   rcases (Φ_bd_above (admm := admm) (admm_kkt := admm_kkt)) with ⟨C,bd⟩
   use C; intro x hx; simp; rw [range] at hx; simp at hx
   rcases hx with ⟨n,eq⟩; rw [← eq, abs_eq_self.2]; exact bd n
   apply (Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_isBounded : IsBounded (range Φ) := (isBounded_iff_subset_ball 0).2  (Φ_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma ey_isBounded' : ∃ (r : ℝ), (range ey) ⊆ ball 0 r := by
   obtain ⟨C,hC⟩ := Φ_bd_above (admm := admm) (admm_kkt := admm_kkt)
   refine ⟨Real.sqrt (τ*ρ*C),?_⟩
   rintro x ⟨n,rfl⟩
   rw [Metric.mem_ball,dist_zero_right]
   have hp : 0 < τ*ρ := mul_pos admm.htau.1 admm.hrho
   have h := (potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n).2.1
   have hd : ‖ey n‖^2/(τ*ρ) ≤ Φ n := by
     simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using h
   have hs : ‖ey n‖^2 ≤ τ*ρ*Φ n := by
     simpa only [mul_comm] using (div_le_iff₀ hp).mp hd
   have hh := hs.trans_lt (mul_lt_mul_of_pos_left (hC n) hp)
   simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_lt_sqrt (sq_nonneg ‖ey n‖) hh

include admm admm_kkt in private lemma ey_isBounded : IsBounded (range ey ) := (isBounded_iff_subset_ball 0).2  (ey_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma unfold_Φ : ∀ n, ‖Φ n‖ = ‖1 / (τ * ρ) * ‖ey n‖ ^ 2
+ ρ * ‖A₂ (e₂ n)‖ ^ 2
+ max (1 - τ) (1 - 1 / τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2‖ := by
   unfold ADMM.Proof.Φ ADMM.Proof.Ψ
   simp

private lemma tau_pos : 0 < τ := by apply admm.htau.1

private lemma rho_pos : 0 < ρ := by exact admm.hrho

private lemma zero_le_tau_mul_rho : 0 ≤ τ * ρ := by
   have h : 0 < τ * ρ := by exact mul_pos tau_pos rho_pos
   apply le_of_lt h

include admm admm_kkt in private lemma max_tau_nonneg : 0 ≤ max (1 - τ) (1 - 1 / τ) := by
   apply (nonneg₃ (admm := admm))

include admm admm_kkt in private lemma max_tau_mul_nonneg :∀ n, 0 ≤ max (1 - τ) (1 - 1 / τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2 :=by
   intro n
   apply mul_nonneg
   · apply mul_nonneg
      (max_tau_nonneg (admm := admm) (admm_kkt := admm_kkt)); apply le_of_lt rho_pos
   · apply pow_nonneg; simp

include admm admm_kkt in private lemma ineq1 : ∀ n, ρ * ‖A₂ (e₂ n)‖ ^ 2 ≤ ‖Φ n‖ := by
   intro n
   have h := potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n
   rw [Real.norm_of_nonneg h.1]
   exact h.2.2

include admm admm_kkt in private lemma Φn_isBounded : ∃ r_Φ , ∀ n, ‖Φ n‖ < r_Φ := by
   have hΦ : ∃ r_Φ, range Φ ⊆ Metric.ball 0 r_Φ := by apply (Φ_isBounded' (admm := admm) (admm_kkt := admm_kkt))
   rcases hΦ with ⟨r_Φ, hΦ⟩
   use r_Φ
   intro n
   have h0 : Φ n ∈ range Φ := by use n
   have h_in_ball : Φ n ∈ Metric.ball 0 r_Φ := by
      apply hΦ h0
   rw [Metric.mem_ball, dist_zero_right] at h_in_ball
   exact h_in_ball

include admm admm_kkt in private lemma A₂e₂_isBounded' : ∃ (r : ℝ), (range (A₂ ∘ e₂) ) ⊆ ball 0 r := by
   obtain ⟨C,hC⟩ := Φ_bd_above (admm := admm) (admm_kkt := admm_kkt)
   refine ⟨Real.sqrt (C/ρ),?_⟩
   rintro x ⟨n,rfl⟩
   rw [Metric.mem_ball,dist_zero_right]
   change ‖A₂ (e₂ n)‖ < Real.sqrt (C/ρ)
   have h := (potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n).2.2
   have hs : ‖A₂ (e₂ n)‖^2 < C/ρ := (lt_div_iff₀ admm.hrho).mpr
     (by simpa only [mul_comm] using h.trans_lt (hC n))
   simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_lt_sqrt (sq_nonneg ‖A₂ (e₂ n)‖) hs

include admm admm_kkt in private lemma A₂e₂_isBounded : IsBounded (range (A₂ ∘ e₂) ) :=
   (isBounded_iff_subset_ball 0).2 (A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma ineq2 : 0 < min 1 (1 + 1 / τ - τ ) * ρ := by apply mul_pos (nonneg₂ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho

include admm admm_kkt in private lemma A₁e₁_A₂e₂_isBounded' : ∃ (r : ℝ), (range (A₁ ∘ e₁ + A₂ ∘ e₂) ) ⊆ ball 0 r := by
  exact (isBounded_iff_subset_ball 0).mp
    (isBounded_range_of_tendsto (fun n => A₁ (e₁ n) + A₂ (e₂ n)) (Seq_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt)))

include admm admm_kkt in private lemma A₁e₁_A₂e₂_isBounded : IsBounded (range (A₁ ∘ e₁ + A₂ ∘ e₂) ) :=
   (isBounded_iff_subset_ball 0).2 (A₁e₁_A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma A₁e₁_isBounded' : ∃ (r : ℝ), range (A₁ ∘ e₁) ⊆ ball 0 r := by

   have h_A₂e₂ : ∃ r1, range (A₂ ∘ e₂) ⊆ ball 0 r1 := by apply (A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))
   rcases h_A₂e₂ with ⟨r1, h_A₂e₂⟩

   have h_A₁e₁_A₂e₂ : ∃ r2, range (A₁ ∘ e₁ + A₂ ∘ e₂) ⊆ ball 0 r2 := by apply (A₁e₁_A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))
   rcases h_A₁e₁_A₂e₂ with ⟨r2, h_A₁e₁_A₂e₂⟩

   let r := r1 + r2
   have hr : r = r1 + r2 := by rfl
   use r

   intros x hx
   rcases hx with ⟨n, rfl⟩

   have h : ‖A₁ (e₁ n) + A₂ (e₂ n)‖ + ‖A₂ (e₂ n)‖ < r1 + r2 := by
      have ha : ‖A₂ (e₂ n)‖ < r1 := by
         have haa : A₂ (e₂ n) ∈ range (A₂ ∘ e₂) := by use n; simp
         have ha_in_ball : A₂ (e₂ n) ∈ Metric.ball 0 r1 := by apply h_A₂e₂ haa
         rw [Metric.mem_ball, dist_zero_right] at ha_in_ball
         exact ha_in_ball
      have hb : ‖A₁ (e₁ n) + A₂ (e₂ n)‖ < r2 := by
         have hbb : A₁ (e₁ n) + A₂ (e₂ n) ∈ range (A₁ ∘ e₁ + A₂ ∘ e₂) := by use n; simp
         have hb_in_ball : A₁ (e₁ n) + A₂ (e₂ n) ∈ Metric.ball 0 r2 := by apply h_A₁e₁_A₂e₂ hbb
         rw [Metric.mem_ball, dist_zero_right] at hb_in_ball
         exact hb_in_ball
      linarith

   have h_ineq : ‖A₁ (e₁ n)‖ ≤ ‖A₁ (e₁ n) + A₂ (e₂ n)‖ + ‖A₂ (e₂ n)‖ := by apply norm_le_add_norm_add

   have h_norm : ‖A₁ (e₁ n)‖ < r := by
      calc ‖A₁ (e₁ n)‖
         _ ≤ ‖A₁ (e₁ n) + A₂ (e₂ n)‖ + ‖A₂ (e₂ n)‖ := h_ineq
         _ < r1 + r2 := h
         _ = r := hr

   have h_dist : dist (A₁ (e₁ n)) 0 < r := by
      rw[← sub_zero (A₁ (e₁ n))] at h_norm
      rw[SeminormedAddGroup.dist_eq (A₁ (e₁ n)) 0]
      simpa only [sub_zero, add_zero, norm_neg] using h_norm

   rw [← Metric.mem_ball] at h_dist
   apply h_dist

include admm admm_kkt in private lemma A₁e₁_isBounded : IsBounded (range (A₁ ∘ e₁) ) :=
   (isBounded_iff_subset_ball 0).2 (A₁e₁_isBounded' (admm := admm) (admm_kkt := admm_kkt))

section FiniteDimensional
variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [FiniteDimensional ℝ F]
include admm admm_kkt in private lemma open_mapping_e₁  (fullrank₁: Function.Injective admm.A₁):
      ∃ C > 0, ∀ n : ℕ, ‖e₁ n‖ ≤ C * ‖A₁ (e₁ n)‖ := by
   rcases inv_bounded₂ A₁ fullrank₁ with ⟨C, ⟨C_pos,hh⟩⟩
   use C; constructor
   ·  exact C_pos
   ·  intro n; exact hh (e₁ n)

include admm admm_kkt in private lemma open_mapping_e₂  (fullrank₂: Function.Injective admm.A₂):
      ∃ C > 0, ∀ n : ℕ, ‖e₂ n‖ ≤ C * ‖A₂ (e₂ n)‖ := by
   rcases inv_bounded₂ A₂ fullrank₂ with ⟨C, ⟨C_pos,hh⟩⟩
   use C; constructor
   ·  exact C_pos
   ·  intro n; exact hh (e₂ n)

include admm admm_kkt in private lemma x₁_isBounded'  (fullrank₁: Function.Injective admm.A₁): ∃ (r : ℝ), (range x₁) ⊆ ball 0 r := by
   rcases (A₁e₁_isBounded' (admm := admm) (admm_kkt := admm_kkt)) with ⟨bound, h₁⟩
   rcases (open_mapping_e₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ with ⟨C, ⟨C_pos, h₂⟩⟩
   rw [range] at h₁
   use C * bound + ‖x₁'‖; intro x hx; rw [range] at hx; simp at hx
   rcases hx with ⟨n,eq⟩
   have A₁e₁_bd : ‖A₁ (e₁ n)‖ < bound := by
      have : A₁ (e₁ n) ∈ {x | ∃ n, A₁ (e₁ n) = x} := by simp
      have : A₁ (e₁ n) ∈ ball 0 bound := by tauto
      simp at this; exact this
   rw [← eq]; simp
   calc
      _ = ‖(x₁ n - x₁') + x₁'‖ := by rw [add_comm, add_sub, add_comm, add_sub_assoc, sub_self, add_zero]
      _ ≤ ‖x₁ n - x₁'‖ + ‖x₁'‖ := by apply norm_add_le
      _ = ‖e₁ n‖ + ‖x₁'‖ := by rw [ADMM.Proof.e₁]
      _ ≤ C * ‖A₁ (e₁ n)‖ + ‖x₁'‖ := by linarith [h₂ n]
      _ < C * bound + ‖x₁'‖ := by linarith [mul_lt_mul_of_pos_left A₁e₁_bd C_pos]

include admm admm_kkt in private lemma x₁_isBounded  (fullrank₁: Function.Injective admm.A₁):
      IsBounded (range x₁) :=
   (isBounded_iff_subset_ball 0).2 ((x₁_isBounded' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁)

include admm admm_kkt in private lemma x₂_isBounded'  (fullrank₂: Function.Injective admm.A₂):
      ∃ (r : ℝ), (range x₂ ) ⊆ ball 0 r := by
   rcases (A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt)) with ⟨bound, h₁⟩
   rcases (open_mapping_e₂ (admm := admm) (admm_kkt := admm_kkt)) fullrank₂ with ⟨C, ⟨C_pos, h₂⟩⟩
   rw [range] at h₁
   use C * bound + ‖x₂'‖; intro x hx; rw [range] at hx; simp at hx
   rcases hx with ⟨n,eq⟩
   have A₂e₂_bd : ‖A₂ (e₂ n)‖ < bound := by
      have : A₂ (e₂ n) ∈ {x | ∃ n, A₂ (e₂ n) = x} := by simp
      have : A₂ (e₂ n) ∈ ball 0 bound := by tauto
      simp at this; exact this
   rw [← eq]; simp
   calc
      _ = ‖(x₂ n - x₂') + x₂'‖ := by rw [add_comm, add_sub, add_comm, add_sub_assoc, sub_self, add_zero]
      _ ≤ ‖x₂ n - x₂'‖ + ‖x₂'‖ := by apply norm_add_le
      _ = ‖e₂ n‖ + ‖x₂'‖ := by rw [ADMM.Proof.e₂]
      _ ≤ C * ‖A₂ (e₂ n)‖ + ‖x₂'‖ := by linarith [h₂ n]
      _ < C * bound + ‖x₂'‖ := by linarith [mul_lt_mul_of_pos_left A₂e₂_bd C_pos]

include admm admm_kkt in private lemma x₂_isBounded  (fullrank₂: Function.Injective admm.A₂):
      IsBounded (range x₂) :=
   (isBounded_iff_subset_ball 0).2 ((x₂_isBounded' (admm := admm) (admm_kkt := admm_kkt)) fullrank₂)

include admm admm_kkt in private lemma y_isBounded'  :
      ∃ (r : ℝ), (range y) ⊆ ball 0 r := by
   rcases (ey_isBounded' (admm := admm) (admm_kkt := admm_kkt)) with ⟨bound, h⟩
   use bound + ‖y'‖; intro x hx; rw [range] at hx h; simp at hx; simp
   rcases hx with ⟨n,eq⟩; rw [← eq]
   have ey_bd : ‖ey n‖ < bound := by
      have : ey n ∈ {x | ∃ n, ey n = x} := by simp
      have : ey n ∈ ball 0 bound := by tauto
      simp at this; exact this
   calc
      _ = ‖(y n) - y' + y'‖ := by rw [add_comm, add_sub, add_comm, add_sub_assoc, sub_self, add_zero]
      _ ≤ ‖y n - y'‖ + ‖y'‖ := by apply norm_add_le
      _ = ‖ey n‖ + ‖y'‖ := by rw [ADMM.Proof.ey]
      _ < bound + ‖y'‖ := by linarith

include admm admm_kkt in private lemma y_isBounded  :  IsBounded (range y) :=
   (isBounded_iff_subset_ball 0).2  (y_isBounded' (admm := admm) (admm_kkt := admm_kkt))

private lemma times_eq : (range (fun n => (x₁ n,  x₂ n, y n ) ))
⊆  (range x₁) ×ˢ  (range x₂) ×ˢ (range y) := by
   simp [range]
   intro x hx
   dsimp at hx
   simp only [mem_prod, mem_setOf_eq]
   rcases hx with ⟨n , hn⟩
   have h1 : x₁ n = x.1 := hn.symm ▸ rfl
   have h2 : x₂ n = x.2.1 := hn.symm ▸ rfl
   have h3 : y  n = x.2.2 := hn.symm ▸ rfl
   exact ⟨ ⟨ n , h1 ⟩, ⟨ n , h2 ⟩, ⟨ n , h3 ⟩⟩

include admm admm_kkt in private lemma xy_isBounded 
      (fullrank₁: Function.Injective admm.A₁) (fullrank₂: Function.Injective admm.A₂):
      IsBounded (range (fun n => (x₁ n,  x₂ n, y n ) )) := by
   apply IsBounded.subset
   apply IsBounded.prod ((x₁_isBounded (admm := admm) (admm_kkt := admm_kkt)) fullrank₁)
   apply IsBounded.prod ((x₂_isBounded (admm := admm) (admm_kkt := admm_kkt)) fullrank₂) (y_isBounded (admm := admm) (admm_kkt := admm_kkt))
   apply times_eq

private structure Converge_Subseq  where
   x₁'' : E₁
   x₂'' : E₂
   y''  : F
   φ    : ℕ → ℕ
   hphi:StrictMono φ
   hconverge:Tendsto (fun n => (x₁ (φ n),  x₂ (φ n), y (φ n))) atTop (𝓝 (x₁'' , x₂'' , y''))

private def Subseq 
      (fullrank₁: Function.Injective admm.A₁) (fullrank₂: Function.Injective admm.A₂): Converge_Subseq (admm := admm) := by
   let x := tendsto_subseq_of_bounded ((xy_isBounded (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
      (inSet (fun n => (x₁ n,  x₂ n, y n )) )
   choose x hx using x
   choose φ hphi1 using hx.2
   exact
      {
         x₁'' := x.1
         x₂'' := x.2.1
         y''  := x.2.2
         φ   := φ
         hphi:= hphi1.1
         hconverge:=hphi1.2
      }

variable (fullrank₁: Function.Injective admm.A₁) (fullrank₂: Function.Injective admm.A₂)
-- Subsequence mapping
local notation "φ" => Converge_Subseq.φ ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- The limit of the subsequence
local notation "x₁''" => Converge_Subseq.x₁'' ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
local notation "x₂''" => Converge_Subseq.x₂'' ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
local notation "y''"  => Converge_Subseq.y'' ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- The subsequence mapping is strictly increasing

include admm admm_kkt in private lemma hphi_StrictMono  : StrictMono φ := ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂).hphi

--lim_{n → ∞} (uₙ ,vₙ ) = 0 -> lim_{n → ∞} uₙ  = 0

include admm admm_kkt in private lemma admm_nhds_prod_eq  : 𝓝 (x₁'' , x₂'' , y'') = 𝓝 x₁'' ×ˢ 𝓝 x₂'' ×ˢ 𝓝 y'' := by
   rw[nhds_prod_eq,nhds_prod_eq]

include admm admm_kkt in private lemma hconverge   : Tendsto (fun n => (x₁ (φ n),  x₂ (φ n), y (φ n)))
atTop (𝓝 x₁'' ×ˢ 𝓝 x₂'' ×ˢ 𝓝 y''):=by
   have := ((Subseq (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂).hconverge
   rw[(admm_nhds_prod_eq (admm := admm) (admm_kkt := admm_kkt))] at this
   exact this

include admm admm_kkt in private lemma x₁_subseq_converge  : Tendsto (fun n => (x₁ (φ n)))  atTop (𝓝 x₁'') :=
   (Filter.tendsto_prod_iff'.1 ((hconverge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)).1

include admm admm_kkt in private lemma x₂_subseq_converge  : Tendsto (fun n => (x₂ (φ n)))  atTop (𝓝 x₂'') :=
   (Filter.tendsto_prod_iff'.1 (Filter.tendsto_prod_iff'.1 ((hconverge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)).2).1

include admm admm_kkt in private lemma y_subseq_converge   : Tendsto (fun n => (y (φ n)))  atTop (𝓝 y'') :=
   (Filter.tendsto_prod_iff'.1 (Filter.tendsto_prod_iff'.1 ((hconverge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)).2).2

private def φ₁'  : ℕ → ℕ+ := by
   intro n
   exact (φ (n + 1)).toPNat'

local notation "φ₁" => (φ₁' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂

include admm admm_kkt in private lemma φ₁_equ   : ∀ n : ℕ , φ₁ n = φ (n + 1) := by
   intro n
   have : φ (n + 1) > 0 := by
      calc φ (n + 1)
         _ ≥ n + 1  := StrictMono.id_le ((hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (n + 1)
         _ > 0      :=by linarith
   exact Nat.sub_one_add_one_eq_of_pos this

-- lim_{ n → ∞} x_n  = x =>  lim_{ n → ∞} x_{n+1}  = x

include admm admm_kkt in private lemma x₁_subseq_converge'  : Tendsto (fun n => (x₁ (φ₁ n)))  atTop (𝓝 x₁'') :=by
   have : (fun n => x₁ (φ₁ n)) = (fun n => (x₁ (φ (n+1)))) :=by
      ext n;rw[(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]
   rw[this , Filter.tendsto_add_atTop_iff_nat (f := (fun n ↦ x₁ (φ n)) ) 1]
   apply (x₁_subseq_converge (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma x₂_subseq_converge'   : Tendsto (fun n => (x₂ (φ₁ n)))  atTop (𝓝 x₂'') :=by
   have : (fun n => x₂ (φ₁ n)) = (fun n => (x₂ (φ (n+1)))) :=by
      ext n;rw[(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]
   rw[this , Filter.tendsto_add_atTop_iff_nat (f := (fun n ↦ x₂ (φ n)) ) 1]
   apply (x₂_subseq_converge (admm := admm) (admm_kkt := admm_kkt))

/- ADMMCluster proof stage. -/

section
-- Subsequence mapping

-- The limit of the subsequence

include admm admm_kkt in private lemma y_subseq_converge'  : Tendsto (fun n => (y (φ₁ n))) atTop (𝓝 y'') := by
   have : (fun n => y (φ₁ n)) = (fun n => (y (φ (n+1)))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]
   rw[this , Filter.tendsto_add_atTop_iff_nat (f := (fun n ↦ y (φ n)) ) 1]
   apply (y_subseq_converge (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma sub_Seq_converge_zero₁  : Tendsto (fun n => A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)))
atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   have : (fun n => (Int.toNat (φ₁ n))) = (fun n => (φ (n+1))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]; simp
   simp at this; rw [this]
   apply StrictMono.comp
   · apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))
   · simp [StrictMono]

-- A₁ (x₁ (φ₁ n)) + A₂ (x₂ (φ₁ n)) - b → 0

include admm admm_kkt in private lemma sub_Seq_converge_zero₂  : Tendsto (fun n => A₁ (x₁ (φ₁ n)) + A₂ (x₂ (φ₁ n)) - b) atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₂ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   have : (fun n => (Int.toNat (φ₁ n))) = (fun n => (φ (n+1))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]; simp
   simp at this; rw [this]
   apply StrictMono.comp
   · apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))
   · simp [StrictMono]

-- A₂ (x₂ ((φ₁ n) + 1) - x₂ (φ₁ n)) → 0

include admm admm_kkt in private lemma sub_Seq_converge_zero₃  : Tendsto (fun n => A₂ (x₂ ((φ₁ n) + 1) - x₂ (φ₁ n))) atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₃ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   have : (fun n => (Int.toNat (φ₁ n))) = (fun n => (φ (n+1))) := by
      ext n; rw [(φ₁_equ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n]; simp
   simp at this; rw [this]
   apply StrictMono.comp
   · apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))
   · simp [StrictMono]

-- The difference between this lemma and the one above is the change of sub-script.
-- A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1)) → 0

include admm admm_kkt in private lemma sub_Seq_converge_zero₃'  : Tendsto (fun n => A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1))) atTop (𝓝 0) := by
   apply Filter.tendsto_iff_seq_tendsto.1 (Seq_converge_zero₃ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   simp; rw [StrictMono]; intro n₁ n₂ h
   have h₁: φ (n₁ + 1) < φ (n₂ + 1) := by apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)); linarith
   have hn₁: φ (n₁ + 1) ≥ 1 := by
      calc
         _ ≥ n₁ + 1 := by apply StrictMono.id_le ((hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
         _ ≥ 1 := by linarith
   apply Nat.sub_lt_sub_right hn₁ h₁

-- (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n))) → 0

include admm admm_kkt in private lemma const_smul_subseq₁  : Tendsto (fun n => (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)))) atTop (𝓝 0) := by
   rw [← smul_zero (( 1 - τ) * ρ )]
   apply Filter.Tendsto.const_smul ((sub_Seq_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (( 1 - τ) * ρ)

-- ρ • A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n)) → 0

include admm admm_kkt in private lemma const_smul_subseq₂  : Tendsto (fun n => ρ • A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n))) atTop (𝓝 0) := by
   have : (fun n => ρ • A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n))) = (fun n => (-ρ) • A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1))) := by
      ext n
      calc
         _ = ρ • (-1) • A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1)) := by simp
         _ = (-ρ) • A₂ (x₂ (φ₁ n) - x₂ ((φ₁ n) - 1)) := by
            rw [smul_comm, neg_one_smul]; simp
   rw [this, ← smul_zero (-ρ)]
   apply Filter.Tendsto.const_smul ((sub_Seq_converge_zero₃' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- u (φ₁ n) converges to (- A₁† y'')

include admm admm_kkt in private lemma u_subseq_converge  : Tendsto (fun n => u (φ₁ n)) atTop (𝓝 (- A₁† y'')) := by
   have : (fun n => u (φ₁ n)) = (fun n => - A₁† ((y (φ₁ n)) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n))
         + A₂ (e₂ (φ₁ n))) + ρ • (A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n))))) := by
      funext n; rw [ADMM.Proof.u]
   rw [this]
   have : Tendsto (fun n => (y (φ₁ n)) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n))
         + A₂ (e₂ (φ₁ n)))) atTop (𝓝 y'') := by
      rw [← add_zero y'']
      apply Filter.Tendsto.add ((y_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((const_smul_subseq₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have h: Tendsto (fun n => (y (φ₁ n)) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n))
         + A₂ (e₂ (φ₁ n))) + ρ • (A₂ (x₂ ((φ₁ n) - 1) - x₂ (φ₁ n)))) atTop (𝓝 y'') := by
      rw [← add_zero y'']
      apply Filter.Tendsto.add (this) ((const_smul_subseq₂ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have : Tendsto (- A₁†) (𝓝 y'') (𝓝 (- A₁† y'')) := by apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   apply Filter.tendsto_iff_seq_tendsto.1 this; apply h

-- v (φ₁ n) converges to (- A₂† y'')

include admm admm_kkt in private lemma v_subseq_converge  : Tendsto (fun n => v (φ₁ n)) atTop (𝓝 (- A₂† y'')) := by
   have : (fun n => v (φ₁ n)) = (fun n => - A₂† (y (φ₁ n) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n))))) := by
      funext n; rw [ADMM.Proof.v]
   rw [this]
   have h: Tendsto (fun n => (y (φ₁ n) + (( 1 - τ) * ρ ) • (A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n))))) atTop (𝓝  y'') := by
      rw [← add_zero y'']
      apply Filter.Tendsto.add ((y_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((const_smul_subseq₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have : Tendsto (- A₂†) (𝓝 y'') (𝓝 (- A₂† y'')) := by apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   apply Filter.tendsto_iff_seq_tendsto.1 this; apply h

-- (nonempty : ∀ (n : ℕ), g n ∈ SubderivAt f (x n)) (lscf : LowerSemicontinuous f)
-- (x_converge : Tendsto x atTop (𝓝 x')) (g_converge : Tendsto g atTop (𝓝 g'))

include admm admm_kkt in private lemma A₁'y_inthesubgradient  : - A₁† y'' ∈ SubderivAt f₁ x₁'':=
   Image_subgradient_closed (fun n ↦ (u_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) (φ₁ n)) admm.lscf₁
   ((x₁_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((u_subseq_converge (admm := admm) (admm_kkt := admm_kkt))   fullrank₁ fullrank₂)

include admm admm_kkt in private lemma A₂'y_inthesubgradient   : - A₂† y'' ∈ SubderivAt f₂ x₂'':=
   Image_subgradient_closed (fun n => (v_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) (φ₁ n)) admm.lscf₂
   ((x₂_subseq_converge' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((v_subseq_converge (admm := admm) (admm_kkt := admm_kkt))   fullrank₁ fullrank₂)

-- lim ‖ x_n ‖ = ‖ lim x_n ‖

include admm admm_kkt in private lemma Satisfying_equational_constraint1'  : Tendsto A₁ (𝓝 x₁'') (𝓝 (A₁ x₁'')) := by
   apply Continuous.tendsto
   apply ContinuousLinearMap.continuous

include admm admm_kkt in private lemma Satisfying_equational_constraint1  :
Tendsto (fun n => A₁ (x₁ (φ n))) atTop (𝓝 (A₁ x₁'')) := by
   apply tendsto_iff_seq_tendsto.1 ((Satisfying_equational_constraint1' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (x₁ ∘ φ)
   apply tendsto_iff_seq_tendsto.1 ((x₁_subseq_converge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply StrictMono.tendsto_atTop
   apply strictMono_id

include admm admm_kkt in private lemma Satisfying_equational_constraint2'  : Tendsto A₂ (𝓝 x₂'') (𝓝 (A₂ x₂'')) := by
   apply Continuous.tendsto
   apply ContinuousLinearMap.continuous

include admm admm_kkt in private lemma Satisfying_equational_constraint2  :
Tendsto (fun n => A₂ (x₂ (φ n))) atTop (𝓝 (A₂ x₂'')) := by
   apply tendsto_iff_seq_tendsto.1 ((Satisfying_equational_constraint2' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (x₂ ∘ φ)
   apply tendsto_iff_seq_tendsto.1 ((x₂_subseq_converge (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply StrictMono.tendsto_atTop
   apply strictMono_id

include admm admm_kkt in private lemma Satisfying_equational_constraint'  :
Tendsto (fun n => ‖A₁ (x₁ (φ n)) + A₂ (x₂ (φ n)) - b‖) atTop (𝓝 ‖(A₁ x₁'') + (A₂ x₂'') - admm.b‖)
:= by
   apply Tendsto.norm
   apply Tendsto.sub_const
   apply Tendsto.add
   apply (Satisfying_equational_constraint1 (admm := admm) (admm_kkt := admm_kkt))
   apply (Satisfying_equational_constraint2 (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma subconverge_zero₂  : Tendsto (fun n =>  ‖A₁ (x₁ (φ n)) + A₂ (x₂ (φ n)) - b‖)  atTop (𝓝 0)
:= by
   apply tendsto_iff_seq_tendsto.1 (converge_zero₂ (admm := admm) (admm_kkt := admm_kkt))
   apply StrictMono.tendsto_atTop
   apply (hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Satisfying_equational_constraint_norm  :
      ‖(A₁ x₁'') + (A₂ x₂'') - admm.b‖ = 0 := by
   apply tendsto_nhds_unique ((Satisfying_equational_constraint' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply (subconverge_zero₂ (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Satisfying_equational_constraint  :
      (A₁ x₁'') + (A₂ x₂'') = admm.b := by
   have h1 := (Satisfying_equational_constraint_norm (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
   apply norm_eq_zero.1 at h1
   apply eq_of_sub_eq_zero h1

include admm admm_kkt in private lemma Iskktpair  : Convex_KKT x₁'' x₂'' y'' admm :=
   {
      subgrad₁ :=(A₁'y_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
      subgrad₂ :=(A₂'y_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
      eq       :=(Satisfying_equational_constraint (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
   }

end

-- Subsequence mapping

-- The point of the subsequence convergence

private def admm_kkt₁  :  KKTPoint admm :=
   KKTPoint.mk x₁''  x₂''  y'' ((Iskktpair (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- e₁ (φ n) → 0
-- x₁ (φ n) → (admm_kkt₁ fullrank₁ fullrank₂).x₁ = x₁''

/- ADMMConvergence proof stage. -/

-- Subsequence mapping

-- The limit of the subsequence

section SelectedCenter
/-- The selected subsequence limit is fixed throughout the terminal argument. -/
local notation "e₁★" => ADMM.Proof.e₁ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "e₂★" => ADMM.Proof.e₂ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "ey★" => ADMM.Proof.ey (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "u★" => ADMM.Proof.u (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "v★" => ADMM.Proof.v (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "Ψ★" => ADMM.Proof.Ψ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))
local notation "Φ★" => ADMM.Proof.Φ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))

include admm admm_kkt in private lemma e₁_subseq_converge_zero :
      Tendsto (e₁★ ∘ φ) atTop (𝓝 0) := by
   have h₁: Tendsto (fun n => (x₁ ∘ φ) n - x₁'') atTop (𝓝 0) := by
      apply tendsto_sub_nhds_zero_iff.2; apply (x₁_subseq_converge (admm := admm) (admm_kkt := admm_kkt))
   have h₂: (fun n => (x₁ ∘ φ) n - x₁'') = (fun n => e₁★ (φ n)) := by
      funext n; rw [ADMM.Proof.e₁]; simp [admm_kkt₁]
   rw [h₂] at h₁; apply h₁

-- e₂ (φ n) → 0
-- x₂ (φ n) → (admm_kkt₁ fullrank₁ fullrank₂).x₂ = x₂''

include admm admm_kkt in private lemma e₂_subseq_converge_zero :
      Tendsto (e₂★ ∘ φ) atTop (𝓝 0) := by
   have h₁: Tendsto (fun n => (x₂ ∘ φ) n - x₂'') atTop (𝓝 0) := by
      apply tendsto_sub_nhds_zero_iff.2; apply (x₂_subseq_converge (admm := admm) (admm_kkt := admm_kkt))
   have h₂: (fun n => (x₂ ∘ φ) n - x₂'') = (fun n => e₂★ (φ n)) := by
      funext n; rw [ADMM.Proof.e₂]; simp [admm_kkt₁]
   rw [h₂] at h₁; apply h₁

-- e₂ (φ n) → 0
-- y (φ n) → (admm_kkt₁ fullrank₁ fullrank₂).y = y''

include admm admm_kkt in private lemma ey_subseq_converge_zero :
      Tendsto (ey★ ∘ φ) atTop (𝓝 0) := by
   have h₁: Tendsto (fun n => (y ∘ φ) n - y'') atTop (𝓝 0) := by
      apply tendsto_sub_nhds_zero_iff.2; apply (y_subseq_converge (admm := admm) (admm_kkt := admm_kkt))
   have h₂: (fun n => (y ∘ φ) n - y'') = (fun n => ey★ (φ n)) := by
      funext n; rw [ADMM.Proof.ey]; simp [admm_kkt₁]
   rw [h₂] at h₁; apply h₁

-- ‖ey (φ n)‖ → 0

include admm admm_kkt in private lemma nrm_ey_subseq_converge_zero :
      Tendsto (fun n => ‖ey★ (φ n)‖) atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.1; apply (ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖ey (φ n)‖^2 → 0

include admm admm_kkt in private lemma sqnrm_ey_subseq_converge_zero :
      Tendsto (fun n => ‖ey★ (φ n)‖^2) atTop (𝓝 0) := by
   rw [← zero_pow]; apply Filter.Tendsto.pow ; apply (nrm_ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)); linarith

-- (1 / (τ * ρ)) * ‖ey (φ n)‖^2 → 0

include admm admm_kkt in private lemma const_sqnrm_ey_subseq_converge_zero :
      Tendsto (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2) atTop (𝓝 0) := by
   rw [← mul_zero]
   apply Filter.Tendsto.const_mul (1 / (τ * ρ)) ((sqnrm_ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- A₁ (e₁ (φ n)) → 0

include admm admm_kkt in private lemma A₁e₁_subseq_converge_zero :
      Tendsto (fun n => A₁ (e₁★ (φ n))) atTop (𝓝 0) := by
   have h₁: Tendsto A₁ (𝓝 0) (𝓝 (A₁ 0)) := by
      apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   simp at h₁; apply Filter.tendsto_iff_seq_tendsto.1 h₁; apply (e₁_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- A₂ (e₂ (φ n)) → 0

include admm admm_kkt in private lemma A₂e₂_subseq_converge_zero :
      Tendsto (fun n => A₂ (e₂★ (φ n))) atTop (𝓝 0) := by
   have h₁: Tendsto A₂ (𝓝 0) (𝓝 (A₂ 0)) := by
      apply Continuous.tendsto; apply ContinuousLinearMap.continuous
   simp at h₁; apply Filter.tendsto_iff_seq_tendsto.1 h₁; apply (e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖A₂ (e₂ (φ n))‖ → 0

include admm admm_kkt in private lemma nrm_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ (φ n))‖) atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.1; apply (A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma sqnrm_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← zero_pow]; apply Filter.Tendsto.pow ; apply (nrm_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)); linarith

-- ρ * ‖A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma const_sqnrm_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ρ * ‖A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← mul_zero]
   apply Filter.Tendsto.const_mul ρ ((sqnrm_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- A₁ (e₁ (φ n)) + A₂ (e₂ (φ n)) → 0

include admm admm_kkt in private lemma A₁e₁_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))) atTop (𝓝 0) := by
   rw [← add_zero 0]
   apply Tendsto.add ((A₁e₁_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- ‖A₁ (e₁ (φ n)) + A₂ (e₂ (φ n))‖ → 0

include admm admm_kkt in private lemma nrm_A₁e₁_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖) atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.1; apply (A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt))

-- ‖A₁ (e₁ (φ n)) + A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma sqnrm_A₁e₁_A₂e₂_subseq_converge_zero:
      Tendsto (fun n => ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← zero_pow]; apply Filter.Tendsto.pow ; apply (nrm_A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)); linarith

-- ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁ (φ n)) + A₂ (e₂ (φ n))‖^2 → 0

include admm admm_kkt in private lemma const_sqnrm_A₁e₁_A₂e₂_subseq_converge_zero :
      Tendsto (fun n => ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
   rw [← mul_zero]
   apply Filter.Tendsto.const_mul ((max (1-τ) (1-(1/τ)))*ρ) ((sqnrm_A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)

-- Φ (φ n) → 0

include admm admm_kkt in private lemma Φ_subseq_converge_zero :
      Tendsto (fun n => Φ★ (φ n)) atTop (𝓝 0) := by
   have h_add: Tendsto (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2 + ρ * ‖A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
      rw [← zero_add 0]
      apply Tendsto.add ((const_sqnrm_ey_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((const_sqnrm_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have h_add': Tendsto (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2 + ρ * ‖A₂ (e₂★ (φ n))‖^2 + ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) atTop (𝓝 0) := by
      rw [← zero_add 0]
      apply Tendsto.add h_add ((const_sqnrm_A₁e₁_A₂e₂_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   have : (fun n => Φ★ (φ n)) = (fun n => (1 / (τ * ρ)) * ‖ey★ (φ n)‖^2 + ρ * ‖A₂ (e₂★ (φ n))‖^2 + ((max (1-τ) (1-(1/τ)))*ρ) * ‖A₁ (e₁★ (φ n)) + A₂ (e₂★ (φ n))‖^2) := by
      funext n; rw [ADMM.Proof.Φ, ADMM.Proof.Ψ]
   rw [this]
   apply h_add'

include admm admm_kkt in private lemma Φ_ge :
      ∀ n , 0 ≤ (fun _ : ℕ ↦ (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) n := by
   intro n
   simp only
   apply Real.iInf_nonneg (f := (fun n ↦ Φ★ (n + 1)))
   intro i
   apply (Φ_is_nonneg (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) (i+1)

include admm admm_kkt in private lemma Φ_bddbelow :
      BddBelow (range (fun n ↦ Φ★ (n + 1))) := by
   simp [BddBelow , lowerBounds]
   use 0
   simp only [mem_setOf_eq]
   intro a
   apply (Φ_is_nonneg (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) (a+1)

include admm admm_kkt in private lemma Φ_le :∀ n : ℕ , (⨅ i, (fun n ↦ Φ★ (n + 1)) i) ≤ Φ★ (φ n.succ) := by
   intro n
   have := ciInf_le ((Φ_bddbelow (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((φ n.succ)-1)
   have h : φ n.succ > 0:= by
      calc _
         _ ≥ n + 1  := StrictMono.id_le ((hphi_StrictMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) (n + 1)
         _ > 0      :=by linarith
   have h2 : 1 ≤ φ n.succ := by linarith[h]
   have h1 : φ n.succ - 1 + 1 = φ n.succ := by apply Nat.sub_add_cancel h2
   rw[h1] at this
   exact this

include admm admm_kkt in private lemma Φ_converge_zero''' :
 Tendsto (fun _ : ℕ ↦ (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) atTop (𝓝 0) := by
   apply squeeze_zero
   apply (Φ_ge (admm := admm) (admm_kkt := admm_kkt))
   apply (Φ_le (admm := admm) (admm_kkt := admm_kkt))
   have :=(Φ_subseq_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
   rw[← tendsto_add_atTop_iff_nat 1] at this
   exact this

include admm admm_kkt in private lemma Φ_converge_zero'' :
 Tendsto (fun _ : ℕ ↦ (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) atTop (𝓝 (⨅ i, (fun n ↦ Φ★ (n + 1)) i)) := by
 apply tendsto_const_nhds

include admm admm_kkt in private lemma Φ_converge_zero' :
      (⨅ i, (fun n ↦ Φ★ (n + 1)) i) = 0  := by
   apply tendsto_nhds_unique ((Φ_converge_zero'' (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   apply (Φ_converge_zero''' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_isMono :
      Antitone (fun n ↦ Φ★ (n + 1)) := by
   apply antitone_nat_of_succ_le
   intro n
   apply (Φ_is_monotone (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) (n+1).toPNat'

include admm admm_kkt in private lemma Φ_converge_zero :
      Tendsto Φ★ atTop (𝓝 0) := by
   rw[← tendsto_add_atTop_iff_nat 1]
   have := tendsto_atTop_ciInf ((Φ_isMono (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂) ((Φ_bddbelow (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂)
   rwa[← (Φ_converge_zero' (admm := admm) (admm_kkt := admm_kkt))]

include admm admm_kkt in private lemma ey_le_Φ  (n : ℕ) :
      (1 / (τ * ρ)) * ‖ey★ n‖ ^ 2 ≤ Φ★ n := by
   exact (potential_component_bounds (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n).2.1

include admm admm_kkt fullrank₁ fullrank₂ in
private theorem selected_center_tendsto :
    Tendsto (fun n => (x₁ n,x₂ n,y n)) atTop (𝓝 (x₁'',x₂'',y'')) := by
  obtain ⟨K₁, _, hA₁⟩ := (A₁).toLinearMap.injective_iff_antilipschitz.mp fullrank₁
  obtain ⟨K₂, _, hA₂⟩ := (A₂).toLinearMap.injective_iff_antilipschitz.mp fullrank₂
  have hpotential := (Φ_converge_zero (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂
  have hdual := fun n => (ey_le_Φ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ n
  have hsecond := fun n => ineq1 (admm := admm)
    (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ ) n
  have hresidual := Seq_converge_zero₁ (admm := admm)
    (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt)) fullrank₁ fullrank₂ )
  have hjoint := _root_.ADMM.tendsto_of_energy_tendsto_zero A₁ A₂ hA₁ hA₂
    (α := 1 / (τ * ρ)) (β := ρ)
    (div_pos zero_lt_one (mul_pos admm.htau.1 admm.hrho)) admm.hrho
    hpotential (Eventually.of_forall hdual) (Eventually.of_forall (fun n => by
      simpa only [Real.norm_of_nonneg ((Φ_is_nonneg (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂))) n)] using hsecond n)) hresidual
  exact hjoint

include admm admm_kkt in private lemma e₁_converge_zero :
      Tendsto e₁★ atTop (𝓝 0) := by
  change Tendsto (fun n => x₁ n - x₁'') atTop (𝓝 0)
  exact tendsto_sub_nhds_zero_iff.mpr (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).fst_nhds

include admm admm_kkt in private lemma e₂_converge_zero :
      Tendsto e₂★ atTop (𝓝 0) := by
  change Tendsto (fun n => x₂ n - x₂'') atTop (𝓝 0)
  exact tendsto_sub_nhds_zero_iff.mpr (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.fst_nhds

include admm admm_kkt in private lemma ey_converge_zero :
      Tendsto ey★ atTop (𝓝 0) := by
  change Tendsto (fun n => y n - y'') atTop (𝓝 0)
  exact tendsto_sub_nhds_zero_iff.mpr (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.snd_nhds

include admm admm_kkt in private lemma A₂e₂_le_Φ (n : ℕ) :
      ‖A₂ (e₂★ n)‖ ^ 2 ≤ (1 / ρ) * Φ★ n := by
   have h := (potential_component_bounds (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n).2.2
   have hd : ‖A₂ (e₂★ n)‖^2 ≤ Φ★ n/ρ := (le_div_iff₀ admm.hrho).mpr
     (by simpa only [mul_comm] using h)
   simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hd

include admm admm_kkt in private lemma A₂e₂_le_Φ'  (n : ℕ) :
      ‖‖A₂ (e₂★ n)‖ ^ 2‖ ≤ (1 / ρ) * Φ★ n := by
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using A₂e₂_le_Φ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂ n

include admm admm_kkt in private lemma A₂e₂_pow_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ n)‖^2) atTop (𝓝 0) := by
  have h := ((A₂).continuous.tendsto 0).comp (e₂_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)
  simpa using h.norm.pow 2

include admm admm_kkt in private lemma A₂e₂_converge_zero :
      Tendsto (fun n => ‖A₂ (e₂★ n)‖) atTop (𝓝 0) := by
  have h := ((A₂).continuous.tendsto 0).comp (e₂_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)
  simpa using h.norm

include admm admm_kkt in private lemma A₁e₁_converge_zero :
      Tendsto (fun n => ‖A₁ (e₁★ n)‖) atTop (𝓝 0) := by
  have h := ((A₁).continuous.tendsto 0).comp (e₁_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)
  simpa using h.norm

include admm admm_kkt in private lemma A₁e₁_converge_zero' :
      Tendsto (fun n => ‖(A₁ ∘ e₁★) n‖) atTop (𝓝 0) := by
  simpa only [Function.comp_apply] using A₁e₁_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂

include admm admm_kkt in private lemma CA₁e₁_converge_zero  (C : ℝ) :
      Tendsto (fun n => C * ‖A₁ (e₁★ n)‖) atTop (𝓝 0) := by
  simpa using Filter.Tendsto.const_mul C (A₁e₁_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)

include admm admm_kkt in private lemma CA₂e₂_converge_zero  (C : ℝ) :
      Tendsto (fun n => C * ‖A₂ (e₂★ n)‖) atTop (𝓝 0) := by
  simpa using Filter.Tendsto.const_mul C (A₂e₂_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)

include admm admm_kkt in private lemma ey_le_Φ'  (n : ℕ) :
      ‖ey★ n‖ ^ 2 ≤ (τ * ρ) * Φ★ n := by
  have h := ey_le_Φ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂ n
  have hp : 0 < τ * ρ := mul_pos admm.htau.1 admm.hrho
  have hd : ‖ADMM.Proof.ey (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n‖ ^ 2 / (τ * ρ) ≤ ADMM.Proof.Φ (admm := admm) (admm_kkt := (admm_kkt₁ (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)) n := by simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h
  simpa only [mul_comm] using (div_le_iff₀ hp).mp hd

include admm admm_kkt in private lemma const_φ_converge_zero :
      Tendsto (fun n => (τ * ρ) * Φ★ n) atTop (𝓝 0) := by
  simpa using Filter.Tendsto.const_mul (τ * ρ) (Φ_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂)

include admm admm_kkt in private lemma ey_sqnrm_converge_zero :
      Tendsto (fun n => ‖ey★ n‖^2)  atTop (𝓝 0) := by
  simpa using (ey_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).norm.pow 2

include admm admm_kkt in private lemma ey_nrm_converge_zero :
      Tendsto (fun n => ‖ey★ n‖)  atTop (𝓝 0) := by
  simpa using (ey_converge_zero (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).norm

include admm admm_kkt in private lemma x₁_converge :
      Tendsto x₁ atTop (𝓝 x₁'') := by
  exact (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).fst_nhds

include admm admm_kkt in private lemma x₂_converge :
      Tendsto x₂ atTop (𝓝 x₂'') := by
  exact (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.fst_nhds

include admm admm_kkt in private lemma y_converge :
      Tendsto y atTop (𝓝 y'') := by
  exact (selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂).snd_nhds.snd_nhds

include admm admm_kkt in
include fullrank₁ fullrank₂ in
private theorem ADMM_convergence :
      ∃ ( _x₁   : E₁) ( _x₂ : E₂) ( _y : F) , Convex_KKT _x₁ _x₂ _y admm
      ∧ ( Tendsto x₁ atTop (𝓝 _x₁)∧ Tendsto x₂ atTop (𝓝 _x₂)∧ Tendsto y atTop (𝓝 _y)) := by
  have h := selected_center_tendsto (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂
  exact ⟨x₁'',x₂'',y'',Iskktpair (admm := admm) (admm_kkt := admm_kkt) fullrank₁ fullrank₂,h.fst_nhds,h.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds⟩

end SelectedCenter

end FiniteDimensional

end Proof

/- The public boundary uses only canonical data and explicit mathematical hypotheses. -/
private def contextOfOrbit
    {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
    {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
    (h : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
    (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
    (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2) : ConvexOrbit E₁ E₂ F where
  f₁ := f₁
  f₂ := f₂
  A₁ := A₁
  A₂ := A₂
  b := b
  cf₁ := hf₁
  cf₂ := hf₂
  x₁ := x₁
  x₂ := x₂
  y := y
  ρ := ρ
  τ := τ
  hrho := hρ
  htau := hτ
  orbit := h

private theorem adjoint_toDual (A : E₁ →L[ℝ] F) (y : F) :
    toDualMap ℝ E₁ (-(ContinuousLinearMap.adjoint A) y)= -((toDualMap ℝ F y).comp A) := by
  ext x
  simp only [toDualMap_apply_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,
    inner_neg_left,ContinuousLinearMap.adjoint_inner_left]

private theorem kkt_iff (p : ConvexOrbit E₁ E₂ F) (a₁ : E₁) (a₂ : E₂) (ell : F) :
    Convex_KKT a₁ a₂ ell p ↔ IsKKT p.f₁ p.f₂ p.A₁ p.A₂ p.b a₁ a₂ (toDualMap ℝ F ell) := by
  have h₁ : -(ContinuousLinearMap.adjoint p.A₁) ell ∈ SubderivAt p.f₁ a₁ ↔
      -((toDualMap ℝ F ell).comp p.A₁) ∈ subdifferentialAt p.f₁ a₁ := by
    rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,adjoint_toDual]
  have h₂ : -(ContinuousLinearMap.adjoint p.A₂) ell ∈ SubderivAt p.f₂ a₂ ↔
      -((toDualMap ℝ F ell).comp p.A₂) ∈ subdifferentialAt p.f₂ a₂ := by
    rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,adjoint_toDual]
  constructor
  · intro hp
    exact ⟨h₁.mp hp.subgrad₁,h₂.mp hp.subgrad₂,hp.eq⟩
  · rintro ⟨hg₁,hg₂,hfeas⟩
    exact ⟨h₁.mpr hg₁,h₂.mpr hg₂,hfeas⟩

section API
variable {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
variable {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
variable (h : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
variable (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
variable (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2)
include h hf₁ hf₂ hρ hτ

/-- Each positive-index step decreases the potential centered at any KKT triple.
The two positive coefficients control the second image step and feasibility. -/
public theorem IsOrbit.potential_descent (a₁ : E₁) (a₂ : E₂) (ell : F)
    (hk : IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) (n : ℕ+) :
    potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ n) (x₂ n) (y n) -
      potential A₁ A₂ ρ τ a₁ a₂ ell (x₁ (n+1)) (x₂ (n+1)) (y (n+1)) ≥
      min τ (1+τ-τ^2)*ρ*‖A₂ (x₂ n-x₂ (n+1))‖^2 +
      min 1 (1+1/τ-τ)*ρ*‖A₁ (x₁ (n+1)-a₁)+A₂ (x₂ (n+1)-a₂)‖^2 := by
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  exact Proof.Φ_isdescending (admm:=p) (admm_kkt:=sol) n

/-- For convex Hilbert-space ADMM, feasibility residuals have summable squares.
An existing KKT point is sufficient; no injectivity of the block maps is required. -/
public theorem IsOrbit.summable_residual_sq
    (hk : ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) :
    Summable (fun n => ‖A₁ (x₁ n)+A₂ (x₂ n)-b‖^2) := by
  obtain ⟨a₁,a₂,ell,hk⟩ := hk
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  have hs := Proof.Summable₁ (admm:=p) (admm_kkt:=sol)
  have he := (kkt_iff p a₁ a₂ ell).mp sol.h |>.2.2
  convert hs using 1
  funext n
  congr 2
  dsimp only [Proof.e₁,Proof.e₂,p,contextOfOrbit,sol]
  rw [map_sub,map_sub]
  change A₁ (x₁ n)+A₂ (x₂ n)-b = A₁ (x₁ n)-A₁ a₁+(A₂ (x₂ n)-A₂ a₂)
  change A₁ a₁+A₂ a₂=b at he
  rw [←he]
  abel

/-- The second block's image increments have summable squares, even without injectivity. -/
public theorem IsOrbit.summable_second_image_step_sq
    (hk : ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell)) :
    Summable (fun n => ‖A₂ (x₂ (n+1)-x₂ n)‖^2) := by
  obtain ⟨a₁,a₂,ell,hk⟩ := hk
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  exact Proof.Summable₂ (admm:=p) (admm_kkt:=sol)

end API

end Hilbert

section FiniteTerminal
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {f₁ : E₁ → ℝ} {f₂ : E₂ → ℝ} {A₁ : E₁ →L[ℝ] F} {A₂ : E₂ →L[ℝ] F}
variable {b : F} {ρ τ : ℝ} {x₁ : ℕ → E₁} {x₂ : ℕ → E₂} {y : ℕ → F}
variable (h : IsOrbit f₁ f₂ A₁ A₂ b ρ τ x₁ x₂ y)
variable (hf₁ : ConvexOn ℝ univ f₁) (hf₂ : ConvexOn ℝ univ f₂)
variable (hρ : 0 < ρ) (hτ : 0 < τ ∧ τ < (1+√5)/2)
include h hf₁ hf₂ hρ hτ
/-- Full ADMM convergence to one KKT triple for the classical relaxed parameter
range. The limiting triple is obtained from the orbit; an arbitrary given KKT
point is used only to control the potential. -/
public theorem IsOrbit.exists_kkt_tendsto
    (hk : ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell))
    (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂) :
    ∃ a₁ a₂ ell, IsKKT f₁ f₂ A₁ A₂ b a₁ a₂ (toDualMap ℝ F ell) ∧
      Tendsto (fun n => (x₁ n,x₂ n,y n)) atTop (𝓝 (a₁,a₂,ell)) := by
  obtain ⟨a₁,a₂,ell,hk⟩ := hk
  let p := contextOfOrbit h hf₁ hf₂ hρ hτ
  let sol : KKTPoint p := ⟨a₁,a₂,ell,(kkt_iff p a₁ a₂ ell).mpr hk⟩

  obtain ⟨u,v,z,hK,hu,hv,hz⟩ := Proof.ADMM_convergence (admm:=p) (admm_kkt:=sol) hA₁ hA₂
  exact ⟨u,v,z,(kkt_iff p u v z).mp hK,hu.prodMk_nhds (hv.prodMk_nhds hz)⟩
end FiniteTerminal
end ADMM
