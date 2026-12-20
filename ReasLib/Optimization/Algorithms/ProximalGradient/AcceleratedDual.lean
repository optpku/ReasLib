/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Algorithms.ProximalGradient.FISTA

/-!
# Accelerated dual proximal-gradient trajectories

The fast dual method takes a proximal step from an extrapolated dual point
and updates the extrapolation using the FISTA momentum sequence. The
primal representation includes an argmax at each extrapolated point.
The trajectory lemmas identify its dual coordinates with the accelerated
iteration for the smooth and nonsmooth dual terms in primal-space coordinates.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

universe u v

noncomputable section

namespace IsFastDualProximalGradientPrimalTrajectory

section

variable {V : Type v} [AddCommGroup V] [Module ℝ V]
variable {y w : ℕ → V} {t : ℕ → ℝ}

/-- Under the initialization `t₀ = 1`, the momentum recursion is equivalent to the split
form given by the first extrapolation identity `w¹ = y¹` and the reindexed successor clause. -/
theorem sourceMomentum_iff_shifted
    (ht_zero : t 0 = 1) :
    (∀ k : ℕ,
        w (k + 1) =
          y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k)) ↔
      w 1 = y 1 ∧
        ∀ k : ℕ,
          w (k + 2) =
            y (k + 2) + ((t (k + 1) - 1) / t (k + 2)) •
              (y (k + 2) - y (k + 1)) := by
  constructor
  · intro hsource
    refine ⟨?_, ?_⟩
    · simpa [ht_zero] using hsource 0
    · intro k
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsource (k + 1)
  · rintro ⟨hfirst, hsucc⟩ k
    cases k with
    | zero =>
        simpa [ht_zero]
          using hfirst
    | succ k =>
        simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsucc k

end

end IsFastDualProximalGradientPrimalTrajectory

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A quadruple of sequences `(u^k, y^k, w^k, t_k)` follows the fast dual
proximal-gradient method in primal representation when `L` is an admissible constant stepsize
parameter (a positive real satisfying `(L : ℝ) ≥ ‖A‖² / σ`), the initial conditions are `w^0 = y^0 = y0` and
`t_0 = 1`, each `u^k` maximizes
`u ↦ ⟪u, Aᵀ w^k⟫ - f(u)`, each `y^(k+1)` is obtained from the primal proximal step at `w^k`,
the scalar sequence satisfies `t_(k+1) = (1 + sqrt (1 + 4 t_k^2)) / 2`, and the momentum update
is `w^(k+1) = y^(k+1) + ((t_k - 1) / t_(k+1)) (y^(k+1) - y^k)`. -/
class IsFastDualProximalGradientPrimalTrajectory
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (y0 : V) (u : ℕ → E) (y w : ℕ → V) (t : ℕ → ℝ) : Prop where
  /-- The initial dual iterate is the prescribed point `y0`. -/
  y_zero : y 0 = y0
  /-- The extrapolated sequence starts from the same prescribed point `y0`. -/
  w_zero : w 0 = y0
  /-- The acceleration parameter is initialized by `t_0 = 1`. -/
  t_zero : t 0 = 1
  /-- At each step, `u^k` is a maximizer of `u ↦ ⟪u, Aᵀ w^k⟫ - f(u)`. -/
  primal_step (k : ℕ) :
    u k ∈ dual_proximal_gradient_primal_x_argmax f A (w k)
  /-- At each step, `y^(k+1)` lies in the primal proximal update set based at `w^k`. -/
  dual_step (k : ℕ) :
    y (k + 1) ∈ dual_proximal_gradient_primal_y_step g A (u k) (w k) L
  /-- The acceleration scalars satisfy the FISTA momentum recursion. -/
  acceleration_step (k : ℕ) :
    t (k + 1) = fista_momentum_update (t k)
  /-- For every `k`, the extrapolated iterate satisfies the extrapolation recursion. -/
  momentum_step (k : ℕ) :
    w (k + 1) =
      y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k)

/-- The function coercion gives the primal argmax, dual proximal, scalar acceleration, and
extrapolation laws of a fast dual proximal-gradient primal trajectory at a given iteration. -/
instance IsFastDualProximalGradientPrimalTrajectory.instCoeFun
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (y0 : V) (u : ℕ → E) (y w : ℕ → V) (t : ℕ → ℝ) :
    CoeFun
      (IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t)
      (fun _ ↦
        ∀ k : ℕ,
          u k ∈ dual_proximal_gradient_primal_x_argmax f A (w k) ∧
            y (k + 1) ∈ dual_proximal_gradient_primal_y_step g A (u k) (w k) L ∧
              t (k + 1) = fista_momentum_update (t k) ∧
                w (k + 1) =
                  y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k))
    where
  coe h k := ⟨h.primal_step k, h.dual_step k, h.acceleration_step k, h.momentum_step k⟩

variable {f : E → EReal} {g : V → EReal} {A : E →ₗ[ℝ] V} {σ : PosReal}
variable {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
variable {y0 : V} {u : ℕ → E} {y w : ℕ → V} {t : ℕ → ℝ}

namespace IsFastDualProximalGradientPrimalTrajectory

/-- The primal argmax, dual proximal, scalar acceleration, and extrapolation laws at a given
iteration of a fast dual proximal-gradient primal trajectory. -/
theorem step
    (h :
      IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t)
    (k : ℕ) :
    u k ∈ dual_proximal_gradient_primal_x_argmax f A (w k) ∧
      y (k + 1) ∈ dual_proximal_gradient_primal_y_step g A (u k) (w k) L ∧
      t (k + 1) = fista_momentum_update (t k) ∧
      w (k + 1) =
        y (k + 1) + ((t k - 1) / t (k + 1)) • (y (k + 1) - y k) := by
  exact ⟨h.primal_step k, h.dual_step k, h.acceleration_step k, h.momentum_step k⟩

/-- The first extrapolated iterate of a fast dual proximal-gradient primal trajectory equals
its first dual iterate, `w¹ = y¹`. -/
theorem first_momentum_step
    (htraj :
      IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t) :
    w 1 = y 1 := by
  exact ((sourceMomentum_iff_shifted htraj.t_zero).1
    htraj.momentum_step).1

/-- The extrapolation equation for a fast dual proximal-gradient primal trajectory at the
successor index `k + 2`. -/
theorem momentumStepSucc
    (htraj :
      IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t)
    (k : ℕ) :
    w (k + 2) =
      y (k + 2) + ((t (k + 1) - 1) / t (k + 2)) •
        (y (k + 2) - y (k + 1)) := by
  exact ((sourceMomentum_iff_shifted htraj.t_zero).1
    htraj.momentum_step).2 k

/-- The acceleration field of a fast dual proximal-gradient primal trajectory expands to the
FISTA scalar formula
`t_(k+1) = (1 + sqrt (1 + 4 t_k^2)) / 2`. -/
theorem acceleration_step_formula
    (h : IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t) (k : ℕ) :
    t (k + 1) = (1 + Real.sqrt (1 + 4 * (t k) ^ (2 : ℕ))) / 2 := by
  simpa [fista_momentum_update_eq] using h.acceleration_step k

/-- The scalar sequence of a fast dual proximal-gradient primal trajectory agrees with the
canonical FISTA momentum sequence. -/
theorem momentum_eqFistaSequence
    (h : IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t) :
    ∀ n : ℕ, t n = fista_momentum_sequence n := by
  intro n
  induction n with
  | zero =>
      simpa using h.t_zero
  | succ n ih =>
      simpa [ih, fista_momentum_sequence_succ] using h.acceleration_step n

end IsFastDualProximalGradientPrimalTrajectory

end

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- A dual proximal-gradient trajectory with explicit iterates and the canonical FISTA momentum
recursion. The dual update is based at the extrapolated sequence and the initial iterates are fixed. -/
structure IsFastDualProximalGradientDualTrajectory
    (A : E →L[ℝ] V) (σ : PosReal) (G : V → EReal) (gradF : V → V)
    (L : DualBasedProximalGradientDualStepsizeParameter A σ) (y0 : V) (y w : ℕ → V) : Prop where
  /-- The initial dual iterate is the prescribed point `y0`. -/
  y_zero : y 0 = y0
  /-- The extrapolated sequence starts from the same prescribed point `y0`. -/
  w_zero : w 0 = y0
  /-- At each step, the next dual iterate lies in the dual proximal update set based
  at `w^k`. -/
  dual_step (k : ℕ) :
    y (k + 1) ∈ dual_based_proximal_gradient_dual_step G gradF L (w k)
  /-- For every `k`, the extrapolated iterate satisfies the literal textbook momentum recursion. -/
  momentum_step (k : ℕ) :
    w (k + 1) =
      y (k + 1) +
        ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
          (y (k + 1) - y k)

namespace IsFastDualProximalGradientDualTrajectory

variable {A : E →L[ℝ] V} {σ : PosReal} {G : V → EReal} {gradF : V → V}
variable {L : DualBasedProximalGradientDualStepsizeParameter A σ} {y0 : V} {y w : ℕ → V}

/-- The dual update and momentum equations at one iteration of a trajectory. -/
theorem step
    (htraj : IsFastDualProximalGradientDualTrajectory A σ G gradF L y0 y w) (k : ℕ) :
    y (k + 1) ∈ dual_based_proximal_gradient_dual_step G gradF L (w k) ∧
      w (k + 1) =
        y (k + 1) +
          ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
            (y (k + 1) - y k) := by
  exact ⟨htraj.dual_step k, htraj.momentum_step k⟩

/-- The momentum update family is equivalent to its base case and reindexed successor clauses. -/
theorem sourceMomentum_iff_shifted :
    (∀ k : ℕ,
        w (k + 1) =
          y (k + 1) +
            ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
              (y (k + 1) - y k)) ↔
      w 1 = y 1 ∧
        ∀ k : ℕ,
          w (k + 2) =
            y (k + 2) +
              ((fista_momentum_sequence (k + 1) - 1) /
                  fista_momentum_sequence (k + 2)) •
                (y (k + 2) - y (k + 1)) := by
  exact IsFastDualProximalGradientPrimalTrajectory.sourceMomentum_iff_shifted
    fista_momentum_sequence_zero

/-- A trajectory satisfies the first extrapolation identity `w¹ = y¹`. -/
theorem first_momentum_step
    (htraj : IsFastDualProximalGradientDualTrajectory A σ G gradF L y0 y w) :
    w 1 = y 1 := by
  exact ((sourceMomentum_iff_shifted).1 htraj.momentum_step).1

/-- A trajectory satisfies the reindexed successor form of the momentum clause. -/
theorem momentumStepSucc
    (htraj : IsFastDualProximalGradientDualTrajectory A σ G gradF L y0 y w) (k : ℕ) :
    w (k + 2) =
      y (k + 2) +
        ((fista_momentum_sequence (k + 1) - 1) /
            fista_momentum_sequence (k + 2)) •
          (y (k + 2) - y (k + 1)) := by
  exact ((sourceMomentum_iff_shifted).1 htraj.momentum_step).2 k

/-- Construct a trajectory from its initial, dual-step, and momentum equations. -/
def ofSourceMomentum
    (hy_zero : y 0 = y0)
    (hw_zero : w 0 = y0)
    (hdual_step :
      ∀ k : ℕ, y (k + 1) ∈ dual_based_proximal_gradient_dual_step G gradF L (w k))
    (hsource_momentum :
      ∀ k : ℕ,
        w (k + 1) =
          y (k + 1) +
            ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
              (y (k + 1) - y k)) :
    IsFastDualProximalGradientDualTrajectory A σ G gradF L y0 y w :=
  { y_zero := hy_zero
    w_zero := hw_zero
    dual_step := hdual_step
    momentum_step := hsource_momentum }

/-- A trajectory satisfies its literal FISTA momentum formula. -/
theorem momentumStepSource
    (htraj : IsFastDualProximalGradientDualTrajectory A σ G gradF L y0 y w) (k : ℕ) :
    w (k + 1) =
      y (k + 1) +
        ((fista_momentum_sequence k - 1) / fista_momentum_sequence (k + 1)) •
          (y (k + 1) - y k) :=
  htraj.momentum_step k

end IsFastDualProximalGradientDualTrajectory

end

open scoped Gradient
open InnerProductSpace (toDualMap)

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

/-- The dual coordinates of a fast dual proximal-gradient primal trajectory follow the
fast dual trajectory for the Riesz pullbacks of the smooth and nonsmooth split terms.
The initial point, extrapolated iterates and admissible parameter are preserved. -/
theorem IsFastDualProximalGradientPrimalTrajectory.toDualTrajectory
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {y0 : V} {u : ℕ → E} {y w : ℕ → V} {t : ℕ → ℝ}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (htraj : IsFastDualProximalGradientPrimalTrajectory f g A σ L y0 u y w t) :
    IsFastDualProximalGradientDualTrajectory
      A.toContinuousLinearMap σ
        (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z))
        (fun z : V ↦ ∇
          (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) L y0 y w := by
  let Fexp : V → EReal := fun z ↦ conjugate_function_primal f (A.adjoint z)
  let Gexp : V → EReal := fun z ↦ conjugate_function_primal g (-z)
  let gradFexp : V → V := fun z ↦ ∇ (fun z' : V ↦ (Fexp z').toReal) z
  have hF_eq : (fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)) = Fexp := by
    funext z
    exact dual_based_proximal_gradient_dual_F_primal_apply f A z
  have hG_eq : (fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)) = Gexp := by
    funext z
    exact dual_based_proximal_gradient_dual_G_primal_apply g z
  have hFreal_eq :
      (fun z : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)).toReal) = fun z ↦ (Fexp z).toReal := by
    funext z
    simpa [Fexp] using
      congrArg EReal.toReal (dual_based_proximal_gradient_dual_F_primal_apply f A z)
  have hgradF_eq : (fun z : V ↦ ∇
      (fun x : V ↦ (dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V x)).toReal) z) = gradFexp := by
    funext z
    exact congrArg (fun φ : V → ℝ ↦ ∇ φ z) hFreal_eq
  refine
    IsFastDualProximalGradientDualTrajectory.ofSourceMomentum
      htraj.y_zero
      htraj.w_zero
      ?_
      ?_
  · intro k
    have huk_eq :
        u k = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (A.adjoint (w k)) :=
      dualPrimalArgmax_eqConjugateGradient
        f
        g
        A
        h_problem
        (htraj.primal_step k)
    have hy_step :
        y (k + 1) ∈
          dual_proximal_gradient_primal_y_step
            g
            A
            (∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) (A.adjoint (w k)))
            (w k)
            (L : PosReal) := by
      simpa [huk_eq] using htraj.dual_step k
    have hy_dual :
        y (k + 1) ∈
          dual_based_proximal_gradient_dual_step
            Gexp
            gradFexp
            (L : PosReal)
            (w k) := by
      simpa [Gexp, gradFexp, Fexp] using
        (dualBasedDualStep_iff_memDualPrimalYStepZeroShift
          f
          g
          A
          h_problem
          (y (k + 1))
          (w k)
          (L : PosReal)).2 hy_step
    rw [hG_eq, hgradF_eq]
    exact hy_dual
  · intro k
    simpa [htraj.momentum_eqFistaSequence k, htraj.momentum_eqFistaSequence (k + 1)] using
      htraj.momentum_step k

end
