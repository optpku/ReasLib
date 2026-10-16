import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0d6b42ffe9e671706e7885fd



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

/- Definition 3.4 is `source-facing` in the inequality-constrained duality API. Its primitive data
are the Lagrangian and the resulting dual objective. Chapter 2's `effective_domain` remains the
owner abstraction for finite-valued loci, but the multiplier nonnegativity condition belongs to
the separate source-facing dual-domain layer rather than being folded into the dual objective
itself. Accordingly, `q` is the raw Lagrangian infimum, while the admissible dual multipliers are
described by coordinatewise nonnegativity together with lower-finiteness of `q`. -/

section

variable {E : Type u} {m : ℕ}
variable (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))

local notation "MultiplierSpace" => EuclideanSpace ℝ (Fin m)

/-  The Lagrangian associated to `f`, the inequality-constraint map `g`, and a multiplier vector. -/

def recovered_0 (multiplier : MultiplierSpace) : E → ℝ :=
  fun x ↦ f x + dotProduct multiplier (g x)

-- Proof sketch: unfold `lagrangian`; the statement is exactly its defining formula.
/-  The Lagrangian is the objective value plus the Euclidean pairing of the multiplier with the
constraint vector. -/

example : @recovered_0 = @_root_.lagrangian := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (multiplier : MultiplierSpace) (x : E) :
    lagrangian f g multiplier x = f x + dotProduct multiplier (g x) := by
  first
  | exact _root_.lagrangian_apply
  | exact _root_.lagrangian_apply (multiplier := multiplier) (x := x)
  | solve | apply _root_.lagrangian_apply <;> assumption

#print axioms recovered_1

def recovered_2 (multiplier : MultiplierSpace) : EReal :=
  sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X)

-- Proof sketch: unfold `lagrangian_dual_objective`; the statement is exactly its defining
-- infimum formula.
/-  Evaluating the dual objective at a multiplier gives the infimum of the `EReal`-valued
Lagrangian over `X`. -/

example : @recovered_2 = @_root_.lagrangian_dual_objective := rfl
#print axioms recovered_2

theorem recovered_3
    (multiplier : MultiplierSpace) :
    lagrangian_dual_objective X f g multiplier =
      sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X) := by
  first
  | exact _root_.lagrangian_dual_objective_eq_sInf
  | exact _root_.lagrangian_dual_objective_eq_sInf (multiplier := multiplier)
  | solve | apply _root_.lagrangian_dual_objective_eq_sInf <;> assumption

#print axioms recovered_3

def recovered_4 : Set MultiplierSpace :=
  {multiplier | ∀ i : Fin m, 0 ≤ multiplier i} ∩
    effective_domain (fun μ ↦ -lagrangian_dual_objective X f g μ)

-- Proof sketch: unfold `lagrangian_dual_effective_domain` to `effective_domain (-q)` and use the
-- `EReal` identity `-q(λ) < ⊤ ↔ q(λ) ≠ ⊥ ↔ ⊥ < q(λ)`.
/-  A multiplier lies in `dom (-q)` exactly when it is coordinatewise nonnegative and the dual
objective is greater than `-∞` there. -/

example : @recovered_4 = @_root_.lagrangian_dual_effective_domain := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    (multiplier : MultiplierSpace) :
    multiplier ∈ lagrangian_dual_effective_domain X f g ↔
      (∀ i : Fin m, 0 ≤ multiplier i) ∧ ⊥ < lagrangian_dual_objective X f g multiplier := by
  first
  | exact _root_.mem_lagrangian_dual_effective_domain
  | exact _root_.mem_lagrangian_dual_effective_domain (multiplier := multiplier)
  | solve | apply _root_.mem_lagrangian_dual_effective_domain <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_0d6b42ffe9e671706e7885fd
