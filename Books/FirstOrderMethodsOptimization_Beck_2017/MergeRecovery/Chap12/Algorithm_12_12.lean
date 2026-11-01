import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_13
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_12
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_12.Spaces
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Proposition_12_4
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

open TwoDimensionalTV WithLp

variable {m n : ℕ}

/- The auxiliary primal image `u = Aᵀ z + d` used in step (a) of the two-dimensional
anisotropic TV FDPG method, where `z` is the canonical `L²` dual pair in
`WithLp 2 (ℝ^(m × (n - 1)) × ℝ^((m - 1) × n))`. -/
private def source0_two_dimensional_tv_l1_fdpg_initial_state
    (d : MatrixSpace m n) (lam : PosReal) (p0 : HorizontalSpace m n) (q0 : VerticalSpace m n) :
    FISTAState (DualSpace m n) :=
  let z0 := toLp 2 (p0, q0)
  let u0 := two_dimensional_tv_l1_fdpg_primal_point d z0
  let z1 := two_dimensional_tv_l1_fdpg_dual_update lam u0 z0
  { xPrev := z0
    xCur := z1
    tCur := fista_momentum_sequence 0 }

/- One concrete FDPG step on the canonical FISTA bridge state. -/
private def source0_two_dimensional_tv_l1_fdpg_state_update
    (d : MatrixSpace m n) (lam : PosReal) (state : FISTAState (DualSpace m n)) :
    FISTAState (DualSpace m n) :=
  let zExtrap := fista_extrapolated_point state
  let u := two_dimensional_tv_l1_fdpg_primal_point d zExtrap
  let zNext := two_dimensional_tv_l1_fdpg_dual_update lam u zExtrap
  { xPrev := state.xCur
    xCur := zNext
    tCur := fista_momentum_update state.tCur }

/- The private recursive FISTA bridge state whose `xPrev`/`xCur` fields encode consecutive
dual iterates. -/
private def source0_two_dimensional_tv_l1_fdpg_state
    (d : MatrixSpace m n) (lam : PosReal) (p0 : HorizontalSpace m n) (q0 : VerticalSpace m n) :
    ℕ → FISTAState (DualSpace m n)
  | 0 => source0_two_dimensional_tv_l1_fdpg_initial_state d lam p0 q0
  | k + 1 =>
      source0_two_dimensional_tv_l1_fdpg_state_update d lam
        (source0_two_dimensional_tv_l1_fdpg_state d lam p0 q0 k)

/- Unfolding the private recursion at a successor index gives the concrete one-step state
update. -/
section

/- The canonical dual-pair sequence starts from `z⁰ = (p0, q0)`. -/
end

end
