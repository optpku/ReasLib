import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_13
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_5
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

open Matrix

variable {n p : ℕ}
/- Algorithm 12.6 is `source-facing` in the subsection on orthogonal projection onto a polyhedral
set.

Domain sampling against nearby project owners identifies:
- `source-facing`: the named iterate families `u^k`, `y^k`, and `w^k`;
- `core/canonical`: `polyhedral_projection_primal_point`, `polyhedral_projection_dual_update`,
  the pointwise minimum `min` on `EuclideanSpace`, and `PolyhedralProjectionStepsizeParameter` from
  Algorithm 12.5
  for the shared projection data, together with `fista_momentum_sequence` and
  `fista_momentum_update` from Algorithm 10.13 for the scalar recursion
  `t_(k+1) = (1 + √(1 + 4 t_k²)) / 2`;
- `bridge/view`: the private recursive state carrying only the hidden bookkeeping convention
  needed to encode the extrapolation step.

This separates primitive data from derived API as follows: the only genuinely new public owners in
this file are the explicit iterate families `u^k`, `y^k`, and `w^k`, while the scalar sequence
`t_k` is already owned upstream by `fista_momentum_sequence` and should therefore be reused
directly on theorem surfaces rather than reintroduced through a parallel local definition carrying
the polyhedral problem-data binders. The canonical bridge/view layer is the Chapter 12.4 owner
`IsFastDualProximalGradientPrimalTrajectory`, instantiated here by the explicit projection
recursion through the theorem
`polyhedral_projection_fdpg_isFastDualProximalGradientPrimalTrajectory` and its companion
instance below. -/

/- Internal recursion state for the private FDPG helper. -/
private def source0_polyhedral_projection_fdpg_initial_state
    (y0 : EuclideanSpace ℝ (Fin p)) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState") n p :=
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.mk") (y0) (y0) (1)

/- One internal FDPG state update step. -/
private def source0_polyhedral_projection_fdpg_state_update
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A)
    (state : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState") n p) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState") n p :=
  let u := polyhedral_projection_primal_point A d ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.wCur") state)
  let yNext := polyhedral_projection_dual_update A b L u ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.wCur") state)
  let tNext := fista_momentum_update ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.tCur") state)
  (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.mk") (yNext) (yNext + ((((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.tCur") state) - 1) / tNext) • (yNext - ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState.yCur") state))) (tNext)

/- Internal recursion helper for the polyhedral-projection FDPG iterates. -/
private def source0_polyhedral_projection_fdpg_state
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p)) (d : EuclideanSpace ℝ (Fin n))
    (L : PolyhedralProjectionStepsizeParameter A) (y0 : EuclideanSpace ℝ (Fin p)) :
    ℕ → (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_6.0.PolyhedralProjectionFDPGState") n p
  | 0 => source0_polyhedral_projection_fdpg_initial_state y0
  | k + 1 =>
      source0_polyhedral_projection_fdpg_state_update A b d L
        (source0_polyhedral_projection_fdpg_state A b d L y0 k)

/- Algorithm 12.6: for the projection problem
`min_x {(1 / 2) ‖x - d‖^2 : A x ≤ b}`, given an admissible constant parameter `L ≥ ‖A‖₂,₂²`
and an initial point `y⁰ = w⁰ = y0`, the recursive families below generate the FDPG iterates
with step-(a) auxiliary point `u^k = Aᵀ w^k + d`, step-(b) update
`y^(k+1) = w^k - (1 / L) A u^k + (1 / L) min {A u^k - L w^k, b}`, step-(c) momentum recursion
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and step-(d) extrapolation
`w^(k+1) = y^(k+1) + ((t_k - 1) / t_(k+1)) (y^(k+1) - y^k)`. The public API keeps this direct
source-facing recursion and also provides the convenient corollaries `w¹ = y¹` and
`w^(k+2) = y^(k+2) + ((t_(k+1) - 1) / t_(k+2)) (y^(k+2) - y^(k+1))`. -/
section

/- The FDPG dual sequence starts at the prescribed initial point `y⁰ = y0`. -/
end

end
