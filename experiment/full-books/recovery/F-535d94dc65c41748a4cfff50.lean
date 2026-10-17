import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_43
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_535d94dc65c41748a4cfff50





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

open PosReal

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 10.43 is `source-facing`: the textbook introduces smooth approximations and
smoothability for convex real-valued functions. Domain sampling in this workspace shows that the
analytic owner clauses are `ConvexOn ℝ Set.univ` and Chapter 5's `is_l_smooth_on`, while Chapter 6
already owns the positive-parameter type `PosReal`. For downstream Chapter 10 reuse, the primitive
approximation owner is the nonnegative-parameter predicate; the textbook strictly positive
parameter convention is then a thin bridge obtained by coercing `PosReal` to `NNReal`. -/

/-  A function `hμ` is a `1 / μ`-smooth approximation of `h` with nonnegative parameters
`(α, β)` when it is convex, lies between `h` and `h + β μ`, and is globally `(α / μ)`-smooth. -/


abbrev recovered_1 (h hμ : E → ℝ) (α β μ : PosReal) : Prop :=
  IsSmoothApproximationNonneg h hμ (toNNReal α) (toNNReal β) μ


example : @recovered_1 = @_root_.IsSmoothApproximation := rfl
#print axioms recovered_1
namespace IsSmoothApproximation

-- Proof sketch: copy the four fields of `hh`; the lower and upper comparison inequalities are
-- unchanged, and the positive parameters are viewed as nonnegative via `PosReal.toNNReal`.
/-  A positive-parameter smooth approximation is also a nonnegative-parameter smooth approximation
after coercing the parameters to `NNReal`. -/

theorem recovered_2
    {h hμ : E → ℝ} {α β μ : PosReal} (hh : IsSmoothApproximation h hμ α β μ) :
    IsSmoothApproximationNonneg h hμ (toNNReal α) (toNNReal β) μ := by
  first
  | exact _root_.IsSmoothApproximation.toNonneg
  | exact _root_.IsSmoothApproximation.toNonneg (h := h) (hμ := hμ) (α := α) (β := β) (μ := μ) (hh := hh)
  | solve | apply _root_.IsSmoothApproximation.toNonneg <;> assumption

#print axioms IsSmoothApproximation.recovered_2
end IsSmoothApproximation

/-  A function `h : E → ℝ` is nonnegatively `(α, β)`-smoothable if for every `μ > 0` there exists
a `1 / μ`-smooth approximation of `h` with nonnegative parameters `(α, β)`. -/

def recovered_3 (h : E → ℝ) (α β : NNReal) : Prop :=
  ∀ μ : PosReal, ∃ hμ : E → ℝ, IsSmoothApproximationNonneg h hμ α β μ

/-  Definition 10.43: a function `h : E → ℝ` is `(α, β)`-smoothable if for every `μ > 0` there
exists a `1 / μ`-smooth approximation of `h` with parameters `(α, β)`. This is the textbook
positive-parameter view of `is_smoothable_nonneg`. -/

example : @recovered_3 = @_root_.is_smoothable_nonneg := rfl
#print axioms recovered_3

abbrev recovered_4 (h : E → ℝ) (α β : PosReal) : Prop :=
  is_smoothable_nonneg h (toNNReal α) (toNNReal β)

-- Proof sketch: for each `ε > 0`, choose the smoothing parameter `μ = ε / (β + 1)`. The
-- approximation inequalities and convexity of `hμ` yield the Jensen inequality for `h` up to the
-- additive error `β μ < ε`; then remove `ε` via `le_of_forall_pos_le_add`.
/-  A nonnegatively smoothable function is convex on the whole ambient space. -/

example : @recovered_4 = @_root_.is_smoothable := rfl
#print axioms recovered_4

theorem recovered_5
    {h : E → ℝ} {α β : NNReal} (hh : is_smoothable_nonneg h α β) :
    ConvexOn ℝ Set.univ h := by
  first
  | exact _root_.is_smoothable_nonneg_convex
  | exact _root_.is_smoothable_nonneg_convex (h := h) (α := α) (β := β) (hh := hh)
  | solve | apply _root_.is_smoothable_nonneg_convex <;> assumption

#print axioms recovered_5

theorem recovered_6
    {h : E → ℝ} {α β : PosReal} (hh : is_smoothable h α β) :
    ConvexOn ℝ Set.univ h := by
  first
  | exact _root_.is_smoothable_convex
  | exact _root_.is_smoothable_convex (h := h) (α := α) (β := β) (hh := hh)
  | solve | apply _root_.is_smoothable_convex <;> assumption

#print axioms recovered_6

theorem recovered_7
    {h : E → ℝ} {α β : NNReal} (hh : is_smoothable_nonneg h α β) (μ : PosReal) :
    ∃ hμ : E → ℝ, IsSmoothApproximationNonneg h hμ α β μ := by
  first
  | exact _root_.is_smoothable_nonneg_exists_smooth_approximation
  | exact _root_.is_smoothable_nonneg_exists_smooth_approximation (h := h) (α := α) (β := β) (hh := hh) (μ := μ)
  | solve | apply _root_.is_smoothable_nonneg_exists_smooth_approximation <;> assumption

#print axioms recovered_7

theorem recovered_8
    {h : E → ℝ} {α β : PosReal} (hh : is_smoothable h α β) (μ : PosReal) :
    ∃ hμ : E → ℝ, IsSmoothApproximation h hμ α β μ := by
  first
  | exact _root_.is_smoothable_exists_smooth_approximation
  | exact _root_.is_smoothable_exists_smooth_approximation (h := h) (α := α) (β := β) (hh := hh) (μ := μ)
  | solve | apply _root_.is_smoothable_exists_smooth_approximation <;> assumption

#print axioms recovered_8

theorem recovered_9
    {h : E → ℝ} {α β : PosReal} (hh : is_smoothable h α β) :
    is_smoothable_nonneg h (toNNReal α) (toNNReal β) := by
  first
  | exact _root_.is_smoothable_to_nonneg
  | exact _root_.is_smoothable_to_nonneg (h := h) (α := α) (β := β) (hh := hh)
  | solve | apply _root_.is_smoothable_to_nonneg <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_535d94dc65c41748a4cfff50
