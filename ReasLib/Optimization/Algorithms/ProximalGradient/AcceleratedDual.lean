module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Algorithms.ProximalGradient.FISTA

@[expose] public section

universe u v

noncomputable section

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
  constructor
  · intro hsource
    refine ⟨?_, ?_⟩
    · simpa [fista_momentum_sequence_zero] using hsource 0
    · intro k
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsource (k + 1)
  · rintro ⟨hfirst, hsucc⟩ k
    cases k with
    | zero =>
        simpa [fista_momentum_sequence_zero] using hfirst
    | succ k =>
        simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsucc k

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
