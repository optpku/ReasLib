import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_53f2f686f8f61b8069260624



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {m n p : ℕ}

local notation "DualMultiplierSpace" => (Fin m → ℝ) × (Fin p → ℝ)

/- Definition 3.11 is a `source-facing` item in the affine-constrained duality API. The
`core/canonical` owners are Chapter 2's `effective_domain` for finite-valued loci and the chapter
declarations `lagrangianDualObjective` and `dualObjectiveValues` from `Theorem_3_24`. This file
therefore keeps only the source-facing `dom (-q)` and dual-value views, with `dom (-q)` defined
through the owner `effective_domain` rather than storing the derived lower-finiteness condition as
primitive data. -/
recall effective_domain
recall lagrangianDualObjective
recall dualObjectiveValues

variable (X : Set (Fin n → ℝ))
variable (f : (Fin n → ℝ) → EReal)
variable (g : Fin m → (Fin n → ℝ) → EReal)
variable (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ)

local notation "q" => lagrangianDualObjective X f g A b

/-  The effective domain `dom (-q)` consists of the multiplier pairs whose inequality multiplier
is coordinatewise nonnegative and whose dual objective is strictly greater than `-∞`. -/

def recovered_0 :
    Set DualMultiplierSpace :=
  {yz : DualMultiplierSpace | ∀ i : Fin m, 0 ≤ yz.1 i} ∩
    effective_domain (fun yz : DualMultiplierSpace ↦ -q yz.1 yz.2)

-- Proof sketch: unfold `affine_constrained_dual_effective_domain` to the owner
-- `effective_domain (-q)` and rewrite `-q(y, z) < ⊤` as `q(y, z) ≠ ⊥`, equivalently
-- `⊥ < q(y, z)`.
/-  A multiplier pair belongs to `dom (-q)` exactly when `y` is coordinatewise nonnegative and the
dual objective at `(y, z)` is greater than `-∞`. -/

example : @recovered_0 = @_root_.affine_constrained_dual_effective_domain := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (yz : DualMultiplierSpace) :
    yz ∈ affine_constrained_dual_effective_domain X f g A b ↔
      (∀ i : Fin m, 0 ≤ yz.1 i) ∧ ⊥ < q yz.1 yz.2 := by
  first
  | exact _root_.mem_affine_constrained_dual_effective_domain
  | exact _root_.mem_affine_constrained_dual_effective_domain (yz := yz)
  | solve | apply _root_.mem_affine_constrained_dual_effective_domain <;> assumption

#print axioms recovered_1

def recovered_2 : EReal :=
  sSup (dualObjectiveValues X f g A b)

-- Proof sketch: values attained on `dom (-q)` are attained dual objective values, so the
-- `dom (-q)` supremum is bounded above by `sSup (dualObjectiveValues X f g A b)`. Conversely, any
-- attained value is either `⊥`, which is automatically below that supremum, or it comes from a
-- multiplier pair in `dom (-q)`.
/-  The textbook `sup_{(y,z) ∈ dom (-q)} q(y,z)` presentation of the dual value agrees with the
canonical supremum over the owner set `dualObjectiveValues`. -/

example : @recovered_2 = @_root_.affine_constrained_dual_problem_value := rfl
#print axioms recovered_2

theorem recovered_3 :
    affine_constrained_dual_problem_value X f g A b =
      sSup
        ((fun yz : DualMultiplierSpace ↦ q yz.1 yz.2) ''
          affine_constrained_dual_effective_domain X f g A b) := by
  first
  | exact _root_.affine_constrained_dual_problem_value_eq_sSup_image_effective_domain
  | solve | apply _root_.affine_constrained_dual_problem_value_eq_sSup_image_effective_domain <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_53f2f686f8f61b8069260624
