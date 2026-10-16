import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_69462cf7e9f8deb10a0c1fa4



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/- Definition 6.11 is `source-facing` in the Chapter 6 extended-real convex-analysis API.
Domain sampling against nearby scalar/object owners shows:

- `positive_reciprocal_barrier` from Chapter 2 is the existing project pattern for a scalar
  extended-real function defined by a finite branch on a positivity domain and `⊤` elsewhere;
- `huber_function` from Definition 6.8 is the nearby Chapter 6 source-facing owner for a named
  textbook penalty, with the pointwise evaluation formula kept as derived API;
- `l1SquareVariationalSummand` from Lemma 6.69 is only a downstream use of this same quadratic-
  over-linear scalar pattern inside a simplex objective, not a second owner.

There is no upstream mathlib/project owner for this exact extended-real quadratic-over-linear
function, so the canonical owner abstraction in this chapter is the source-facing declaration
`quadratic_over_linear` itself. The primitive data are only the pair `(s, t)`; the displayed
piecewise formula is derived API. -/

/-  Definition 6.11: the extended-real quadratic-over-linear function `φ : ℝ × ℝ → EReal` given
by `φ(s, t) = s^2 / t` for `t > 0`, `φ(0, 0) = 0`, and `φ(s, t) = ∞` in all other cases. -/

def recovered_0 : ℝ × ℝ → EReal :=
  fun p ↦
    if 0 < p.2 then
      ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
    else if p.1 = 0 ∧ p.2 = 0 then
      0
    else
      ⊤


-- Proof sketch: unfold `quadratic_over_linear`; the displayed piecewise formula is exactly the
-- defining expression specialized to the pair `(s, t)`.
/-  Evaluating `φ` at `(s, t)` gives the textbook piecewise formula. -/

example : @recovered_0 = @_root_.quadratic_over_linear := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (s t : ℝ) :
    φ (s, t) =
      if 0 < t then
        ((s ^ (2 : ℕ) / t : ℝ) : EReal)
      else if s = 0 ∧ t = 0 then
        0
      else
        ⊤ := by
  first
  | exact _root_.quadratic_over_linear_apply
  | solve | apply _root_.quadratic_over_linear_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 :
    (φ : ℝ × ℝ → EReal) =
      fun p ↦
        if 0 < p.2 then
          ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
        else if p.1 = 0 ∧ p.2 = 0 then
          0
        else
          ⊤ := by
  first
  | exact _root_.quadratic_over_linear_def
  | solve | apply _root_.quadratic_over_linear_def <;> assumption

#print axioms recovered_2

theorem recovered_3 {s t : ℝ} (ht : 0 < t) :
    φ (s, t) = ((s ^ (2 : ℕ) / t : ℝ) : EReal) := by
  first
  | exact _root_.quadratic_over_linear_of_pos
  | solve | apply _root_.quadratic_over_linear_of_pos <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 :
    φ (0, 0) = 0 := by
  first
  | exact _root_.quadratic_over_linear_zero_zero
  | solve | apply _root_.quadratic_over_linear_zero_zero <;> assumption

#print axioms recovered_4

theorem recovered_5 {s t : ℝ} (ht : t ≤ 0)
    (hst : (s, t) ≠ (0, 0)) :
    φ (s, t) = ⊤ := by
  first
  | exact _root_.quadratic_over_linear_of_nonpos_of_ne_origin
  | solve | apply _root_.quadratic_over_linear_of_nonpos_of_ne_origin <;> assumption

#print axioms recovered_5


end


end Recovery_F_69462cf7e9f8deb10a0c1fa4
