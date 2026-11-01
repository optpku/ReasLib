import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_65
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

variable {n : ℕ}

local notation "E" => Fin n → ℝ

/- Algorithm 10.65 is `source-facing`: the textbook specifies a concrete recursion on the
coordinate vector `x^k ∈ ℝ^n`, together with a noncanonical choice of a maximizing index
`i_k ∈ arg max_i |A_i x^k + b_i|`.

Domain sampling against the surrounding project and the nearby block-coordinate API gives:
- the main public owner should remain the recursive iterate sequence itself, as in Algorithms 8.6,
  8.9, and 10.61;
- the primitive one-step data are the current point, the selected index, and the scalar
  displacement in that coordinate, whose canonical coordinate-space realization is `Pi.single`;
- the noncanonical `arg max` choice should remain explicit as an index-selection rule;
- the maximizing condition should be recorded separately by an admissibility predicate rather than
  hidden behind a chosen witness.

Because the source simultaneously uses rows `A_i`, coordinates `x_j`, and a one-coordinate update,
the faithful ambient model stays the coordinate space `Fin n → ℝ`. -/

/- Algorithm 10.65: given row vectors `A_i`, affine offsets `b_i`, a positive parameter
`L_f^(1)`, an initial point `x^0 = x0`, and a rule selecting an index `i_k`, Algorithm G1
generates the iterate sequence by keeping all coordinates except the selected one fixed and
updating
`x_(i_k)^(k+1) = x_(i_k)^k - (1 / L_f^(1)) (A_(i_k) x^k + b_(i_k))`. -/
def max_row_residual_coordinate_method
    (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal)
    (i : ℕ → E → Fin n) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
      let xk := max_row_residual_coordinate_method A b Lf1 i x0 k
      let ik := i k xk
      xk + Pi.single ik (- (dotProduct (A ik) xk + b ik) / (Lf1 : ℝ))

/- An index-selection rule is admissible for Algorithm G1 when, at each iterate `x^k`, the
selected index `i_k` attains the maximum of the residual profile
`j ↦ |A_j x^k + b_j|`. -/
def max_row_residual_coordinate_method_is_admissible
    (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal)
    (i : ℕ → E → Fin n) (x0 : E) : Prop :=
  ∀ k,
    let xk := max_row_residual_coordinate_method A b Lf1 i x0 k
    ∀ j : Fin n, |dotProduct (A j) xk + b j| ≤ |dotProduct (A (i k xk)) xk + b (i k xk)|

section

variable (A : Fin n → E) (b : Fin n → ℝ) (Lf1 : PosReal) (i : ℕ → E → Fin n) (x0 : E)

local notation "x[" k "]" => max_row_residual_coordinate_method A b Lf1 i x0 k

-- Proof sketch: unfold the recursive definition of `max_row_residual_coordinate_method` at `0`.
/- The Algorithm G1 iterate sequence starts at the prescribed initial point `x^0 = x0`. -/
end

end
