import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Definition_14_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9a5263d25ee83d8008ca5791





-- Declarations for this item will be appended below by the statement pipeline.

universe v

open scoped Gradient

section

variable {p : ℕ} {Ei : Fin p → Type v}

/- Definition 14.2 is `source-facing`: it introduces coordinate-wise minimality for a finite block
product.

Domain sampling against the local block-coordinate API identifies the owner split:
- `core/canonical`: Mathlib's `IsMinOn` owner for one-block slice minimizers;
- `core/canonical`: Chapter 14's `alternating_minimization_block_objective`, specialized to the
  fixed-base case `xNext = xStar`, for the one-block slice itself; and
- `bridge/view`: one-block replacement through `Function.update`, and, in `PiLp 2 Ei`, the
  additive singleton presentation `x + 𝒰[i] d` of the same replacement.

The primitive data are therefore only effective-domain membership and the per-block `IsMinOn`
conditions for the canonical Chapter 14 block objective. Pointwise comparison inequalities and the
additive singleton formula are derived API, not primitive public data. -/
/-  Definition 14.2: a point `xStar` is a coordinate-wise minimum of `F` on the finite block
product if `xStar ∈ dom(F)` and, for every block `i`, the current coordinate `xStar i`
globally minimizes the fixed-base Chapter 14 one-block objective obtained by varying only block
`i`. The additive perturbation formula `xStar + 𝒰[i] d` is the equivalent bridge view in
`PiLp 2 Ei`. -/
@[simp] theorem recovered_1
    (F : ((i : Fin p) → Ei i) → EReal) (x : (i : Fin p) → Ei i) (i : Fin p) :
    alternating_minimization_block_objective F x x i (x i) = F x := by
  first
  | exact _root_.alternating_minimization_block_objective_base_self
  | exact _root_.alternating_minimization_block_objective_base_self (F := F) (x := x) (i := i)
  | solve | apply _root_.alternating_minimization_block_objective_base_self <;> assumption

#print axioms recovered_1

instance recovered_2
    {F : ((i : Fin p) → Ei i) → EReal} {xStar : (i : Fin p) → Ei i}
    [h : is_coordinatewise_minimum F xStar] :
    xStar ∈ effective_domain F :=
  h.mem_effective_domain

/-  At a coordinate-wise minimum, every one-coordinate replacement has objective value at least
`F xStar`. -/

example : @recovered_2 = @_root_.instEffectiveDomainOfIsCoordinatewiseMinimum := rfl
#print axioms recovered_2

theorem is_coordinatewise_minimum.recovered_3
    {F : ((i : Fin p) → Ei i) → EReal} {xStar : (i : Fin p) → Ei i}
    (h : is_coordinatewise_minimum F xStar) (i : Fin p) (y : Ei i) :
    F xStar ≤ F (Function.update xStar i y) := by
  first
  | exact _root_.is_coordinatewise_minimum.le_update
  | exact _root_.is_coordinatewise_minimum.le_update (F := F) (xStar := xStar) (h := h) (i := i) (y := y)
  | solve | apply _root_.is_coordinatewise_minimum.le_update <;> assumption

#print axioms is_coordinatewise_minimum.recovered_3
end

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]

local notation "BlockSpace" => PiLp (2 : ENNReal) Ei


@[simp] theorem recovered_4
    (x : BlockSpace) (i : Fin p) :
    x + 𝒰[i] (0 : Ei i) = x := by
  first
  | exact _root_.add_single_zero
  | exact _root_.add_single_zero (x := x) (i := i)
  | solve | apply _root_.add_single_zero <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (F : BlockSpace → EReal) (x : (i : Fin p) → Ei i) (i : Fin p) (y : Ei i) :
    alternating_minimization_block_objective (fun z ↦ F (WithLp.toLp 2 z)) x x i y =
      F (WithLp.toLp 2 x + 𝒰[i] (y - x i)) := by
  first
  | exact _root_.alternating_minimization_block_objective_toLp_eq_add_single
  | exact _root_.alternating_minimization_block_objective_toLp_eq_add_single (F := F) (x := x) (i := i) (y := y)
  | solve | apply _root_.alternating_minimization_block_objective_toLp_eq_add_single <;> assumption

#print axioms recovered_5

theorem is_coordinatewise_minimum.recovered_6
    {F : BlockSpace → EReal} {xStar : (i : Fin p) → Ei i}
    (h : is_coordinatewise_minimum (fun z ↦ F (WithLp.toLp 2 z)) xStar) (i : Fin p) :
    IsMinOn (fun y : Ei i ↦ F (WithLp.toLp 2 xStar + 𝒰[i] y)) Set.univ 0 := by
  first
  | exact _root_.is_coordinatewise_minimum.isMinOn_add_single
  | exact _root_.is_coordinatewise_minimum.isMinOn_add_single (F := F) (xStar := xStar) (h := h) (i := i)
  | solve | apply _root_.is_coordinatewise_minimum.isMinOn_add_single <;> assumption

#print axioms is_coordinatewise_minimum.recovered_6

theorem is_coordinatewise_minimum.recovered_7
    {F : BlockSpace → EReal} {xStar : (i : Fin p) → Ei i}
    (h : is_coordinatewise_minimum (fun z ↦ F (WithLp.toLp 2 z)) xStar)
    (i : Fin p) (y : Ei i) :
    F (WithLp.toLp 2 xStar) ≤ F (WithLp.toLp 2 xStar + 𝒰[i] y) := by
  first
  | exact _root_.is_coordinatewise_minimum.le_add_single
  | exact _root_.is_coordinatewise_minimum.le_add_single (F := F) (xStar := xStar) (h := h) (i := i) (y := y)
  | solve | apply _root_.is_coordinatewise_minimum.le_add_single <;> assumption

#print axioms is_coordinatewise_minimum.recovered_7
end



end Recovery_F_9a5263d25ee83d8008ca5791
