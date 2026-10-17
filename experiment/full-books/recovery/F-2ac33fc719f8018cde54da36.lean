import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2ac33fc719f8018cde54da36







-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u v

noncomputable section

section SeparableSum

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}

/-  The separable sum of coordinatewise extended-real-valued functions on a finite dependent
product. -/

def recovered_0 (f : ∀ i, E i → EReal) : ((i : ι) → E i) → EReal :=
  fun x ↦ ∑ i, f i (x i)

-- Proof sketch: unfold `separableSum`; it is definitionally the finite coordinatewise sum.
/-  Evaluating `separableSum f` at `x` gives the finite sum of the coordinate functions applied to
the corresponding coordinates of `x`. -/

example : @recovered_0 = @_root_.separableSum := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (f : ∀ i, E i → EReal) (x : (i : ι) → E i) :
    separableSum f x = ∑ i, f i (x i) := by
  first
  | exact _root_.separableSum_apply
  | exact _root_.separableSum_apply (f := f) (x := x)
  | solve | apply _root_.separableSum_apply <;> assumption

#print axioms recovered_1
namespace PiLp

/-  The canonical `PiLp` view of the owner `separableSum`, obtained by evaluating the same
coordinatewise sum on the underlying block family. -/

abbrev recovered_2 (f : ∀ i, E i → EReal) : PiLp (2 : ENNReal) E → EReal :=
  fun x ↦ _root_.separableSum f x

/-  Evaluating the `PiLp` view `PiLp.separableSum` gives the same coordinatewise finite sum. -/

example : @PiLp.recovered_2 = @_root_.PiLp.separableSum := rfl
#print axioms PiLp.recovered_2

@[simp] theorem recovered_3 (f : ∀ i, E i → EReal) (x : PiLp (2 : ENNReal) E) :
    PiLp.separableSum f x = ∑ i, f i (x i) := by
  first
  | exact _root_.PiLp.separableSum_apply
  | exact _root_.PiLp.separableSum_apply (f := f) (x := x)
  | solve | apply _root_.PiLp.separableSum_apply <;> assumption

#print axioms PiLp.recovered_3
end PiLp

end SeparableSum

section PiLpSeparableSumRegularity

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

namespace PiLp

/-  The `PiLp` owner `PiLp.separableSum` inherits properness from the canonical owner
`_root_.separableSum` via the `L²` product equivalence. -/

instance recovered_4
    (f : ∀ i, E i → EReal) [IsProperExtendedRealFunction (_root_.separableSum f)] :
    IsProperExtendedRealFunction (PiLp.separableSum f) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_proper : IsProperExtendedRealFunction (_root_.separableSum f) := inferInstance
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro z
    simpa [PiLp.separableSum, e] using hsum_proper.ne_bot (e z)
  · rcases hsum_proper.effective_domain_nonempty with ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    simpa [PiLp.separableSum, e, mem_effective_domain] using hz

/-  The `PiLp` owner `PiLp.separableSum` inherits lower semicontinuity from the canonical owner
`_root_.separableSum` by precomposition with the `L²` product equivalence. -/

example : @PiLp.recovered_4 = @_root_.PiLp.instIsProperExtendedRealFunctionSeparableSum := rfl
#print axioms PiLp.recovered_4

instance recovered_5
    (f : ∀ i, E i → EReal) [Fact (LowerSemicontinuous (_root_.separableSum f))] :
    Fact (LowerSemicontinuous (PiLp.separableSum f)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_closed : LowerSemicontinuous (_root_.separableSum f) := Fact.out
  exact ⟨by
    simpa [Function.comp, PiLp.separableSum, e] using hsum_closed.comp e.continuous⟩

/-  The `PiLp` owner `PiLp.separableSum` inherits convexity from the canonical owner
`_root_.separableSum` by precomposition with the `L²` product equivalence. -/

example : @PiLp.recovered_5 = @_root_.PiLp.instFactLowerSemicontinuousSeparableSum := rfl
#print axioms PiLp.recovered_5

instance recovered_6
    (f : ∀ i, E i → EReal) [Fact (is_convex_function (_root_.separableSum f))] :
    Fact (is_convex_function (PiLp.separableSum f)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_convex : is_convex_function (_root_.separableSum f) := Fact.out
  exact ⟨by
    simpa [PiLp.separableSum, e] using
      is_convex_function_precompose_linearMap_add hsum_convex e.toLinearMap 0⟩


example : @PiLp.recovered_6 = @_root_.PiLp.instFactIsConvexFunctionSeparableSum := rfl
#print axioms PiLp.recovered_6
end PiLp

end PiLpSeparableSumRegularity

section SeparableProx

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/- Theorem 6.6 is `source-facing`: it asserts that the proximal operator of a separable sum on a
finite product is the product of the coordinatewise proximal operators. Domain sampling shows that
the canonical proximal owner already exists upstream as Chapter 6's set-valued mapping
`prox[...]`, while the genuinely new source-facing object here is only the coordinatewise finite
sum `separableSum`; on `PiLp (2 : ENNReal) E` it is used through the thin bridge
`PiLp.separableSum`. For
`EReal`-valued summands, the separability claim needs the textbook properness of each coordinate
function: no summand may take `⊥`, and every summand must have a nonempty finite domain. The
nonempty-domain part rules out degenerate everywhere-`⊤` coordinates, which would make the
product-space proximal objective identically `⊤` and destroy the coordinatewise product formula.
The theorem is therefore stated directly on `prox[...]`, with the product set expressed by
coordinatewise proximal membership and with coordinatewise properness retained from the textbook
closed proper convex setting.
-/

-- Proof sketch: unfold `prox[PiLp.separableSum f] x` and `prox[f i] (x i)` via
-- `mem_proximal_mapping_iff`, then unfold `proximal_objective` and `PiLp.separableSum`. Use
-- `PiLp.norm_sq_eq_of_L2` to rewrite the product-space quadratic term as the sum of the
-- coordinatewise quadratic terms. Properness supplies both the no-`⊥` condition and a finite
-- comparison point in every coordinate, so points with a `⊤` coordinate cannot become vacuous
-- minimizers of an identically infinite product objective. Under these hypotheses, `IsMinOn` over
-- `Set.univ` separates into the conjunction that each coordinate is a minimizer of its own
-- proximal objective.
-- Theorem 6.6 is proved below after the local coordinate-separation helpers.
/-  Helper for Theorem 6.6: coercing a finite real sum into `EReal` agrees with summing the
coerced real terms. -/

lemma recovered_7 {κ : Type*} (s : Finset κ) (φ : κ → ℝ) :
    (((∑ i ∈ s, φ i : ℝ) : EReal)) = ∑ i ∈ s, ((φ i : ℝ) : EReal) := by
  first
  | exact _root_.ereal_coe_sum
  | exact _root_.ereal_coe_sum (κ := κ) (s := s) (φ := φ)
  | solve | apply _root_.ereal_coe_sum <;> assumption

#print axioms recovered_7

lemma recovered_8
    (f : ∀ i, E i → EReal) (x y : PiLp (2 : ENNReal) E) :
    proximal_objective (PiLp.separableSum f) x y =
      ∑ i, proximal_objective (f i) (x i) (y i) := by
  first
  | exact _root_.separable_proximal_objective_eq_sum_coordinate_objectives
  | exact _root_.separable_proximal_objective_eq_sum_coordinate_objectives (f := f) (x := x) (y := y)
  | solve | apply _root_.separable_proximal_objective_eq_sum_coordinate_objectives <;> assumption

#print axioms recovered_8

lemma recovered_9 {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) :
    (∑ i ∈ s, φ i) ≠ ⊥ := by
  first
  | exact _root_.ereal_sum_ne_bot
  | exact _root_.ereal_sum_ne_bot (κ := κ) (s := s) (φ := φ) (hφ := hφ)
  | solve | apply _root_.ereal_sum_ne_bot <;> assumption

#print axioms recovered_9

lemma recovered_10 {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i < ⊤) :
    (∑ i ∈ s, φ i) < ⊤ := by
  first
  | exact _root_.ereal_sum_lt_top
  | exact _root_.ereal_sum_lt_top (κ := κ) (s := s) (φ := φ) (hφ := hφ)
  | solve | apply _root_.ereal_sum_lt_top <;> assumption

#print axioms recovered_10

theorem recovered_11
    (f : ∀ i, E i → EReal)
    (hf_proper : ∀ i, IsProperExtendedRealFunction (f i)) :
    IsProperExtendedRealFunction (separableSum f) := by
  first
  | exact _root_.separableSum_proper
  | exact _root_.separableSum_proper (f := f) (hf_proper := hf_proper)
  | solve | apply _root_.separableSum_proper <;> assumption

#print axioms recovered_11

instance recovered_12
    (f : ∀ i, E i → EReal) [∀ i, IsProperExtendedRealFunction (f i)] :
    IsProperExtendedRealFunction (separableSum f) :=
  separableSum_proper f (fun i ↦ inferInstance)

/-  Helper for Theorem 6.6: a global minimizer of the separable proximal objective has finite
coordinatewise proximal objectives. -/

example : @recovered_12 = @_root_.instIsProperExtendedRealFunctionSeparableSum := rfl
#print axioms recovered_12

lemma recovered_13
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E)
    (hy : IsMinOn (proximal_objective (PiLp.separableSum f) x) Set.univ y) (i : ι) :
    proximal_objective (f i) (x i) (y i) < ⊤ := by
  first
  | exact _root_.coordinate_objective_lt_top_of_isMinOn_separable
  | exact _root_.coordinate_objective_lt_top_of_isMinOn_separable (f := f) (hf_proper := hf_proper) (x := x) (y := y) (hy := hy) (i := i)
  | solve | apply _root_.coordinate_objective_lt_top_of_isMinOn_separable <;> assumption

#print axioms recovered_13

lemma recovered_14
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E) :
    IsMinOn (proximal_objective (PiLp.separableSum f) x) Set.univ y ↔
      ∀ i, IsMinOn (proximal_objective (f i) (x i)) Set.univ (y i) := by
  first
  | exact _root_.isMinOn_proximal_objective_separable_iff
  | exact _root_.isMinOn_proximal_objective_separable_iff (f := f) (hf_proper := hf_proper) (x := x) (y := y)
  | solve | apply _root_.isMinOn_proximal_objective_separable_iff <;> assumption

#print axioms recovered_14

theorem recovered_15
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x : PiLp (2 : ENNReal) E) :
    prox[PiLp.separableSum f] x = {y : PiLp (2 : ENNReal) E | ∀ i, y i ∈ prox[f i] (x i)} := by
  first
  | exact _root_.prox_separableSum_eq_coordinatewise
  | exact _root_.prox_separableSum_eq_coordinatewise (f := f) (hf_proper := hf_proper) (x := x)
  | solve | apply _root_.prox_separableSum_eq_coordinatewise <;> assumption

#print axioms recovered_15

@[simp] theorem recovered_16
    {f : ∀ i, E i → EReal} (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    {x y : PiLp (2 : ENNReal) E} :
    y ∈ prox[PiLp.separableSum f] x ↔ ∀ i, y i ∈ prox[f i] (x i) := by
  first
  | exact _root_.mem_prox_separableSum_iff
  | exact _root_.mem_prox_separableSum_iff (f := f) (hf_proper := hf_proper) (x := x) (y := y)
  | solve | apply _root_.mem_prox_separableSum_iff <;> assumption

#print axioms recovered_16
end SeparableProx


end


end Recovery_F_2ac33fc719f8018cde54da36
