import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_42
import ReasLib.Analysis.Optimization.StrictFeasibilityMargin
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6081de57c61990afc52cd63





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped BigOperators

universe u

section

variable {E : Type u} {m : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)

/- Theorem 8.42 is `source-facing`: it bounds the Euclidean norm of a dual multiplier in the
superlevel set `S_μ` using the strict-feasibility slack at a Slater point `xBar`. The canonical
owner for the dual objective is Chapter 3's `lagrangian_dual_objective`; the reusable Chapter 8
bridge `dual_constraint_vector` supplies the Euclidean constraint vector attached to the
coordinatewise family `g i x`. -/

/-  The dual-objective superlevel set `S_μ = {λ ∈ ℝ₊^m : q(λ) ≥ μ}` for the inequality-constrained
problem with ambient set `X`, objective `f`, and constraint family `g`. -/

def recovered_0
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) : Set Λ :=
  {lam |
    (∀ i : Fin m, 0 ≤ lam i) ∧
      (μ : EReal) ≤ lagrangian_dual_objective X f (dual_constraint_vector g) lam}

-- Proof sketch: unfold `dual_objective_superlevel_set`; membership is exactly coordinatewise
-- nonnegativity together with the dual-objective lower bound `μ ≤ q(λ)`.
/-  Membership in `dual_objective_superlevel_set X f g μ` means that `λ` is coordinatewise
nonnegative and satisfies `μ ≤ q(λ)`. -/

example : @recovered_0 = @_root_.dual_objective_superlevel_set := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ} {lam : Λ} :
    lam ∈ dual_objective_superlevel_set X f g μ ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
        (μ : EReal) ≤ lagrangian_dual_objective X f (dual_constraint_vector g) lam := by
  first
  | exact _root_.mem_dual_objective_superlevel_set
  | exact _root_.mem_dual_objective_superlevel_set (X := X) (f := f) (g := g) (μ := μ) (lam := lam)
  | solve | apply _root_.mem_dual_objective_superlevel_set <;> assumption

#print axioms recovered_1

def recovered_2 [NeZero m] (g : Fin m → E → ℝ) (x : E) : ℝ :=
  ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
    (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x)

-- Proof sketch: unfold `strict_feasibility_margin`; it is definitionally the finite minimum of
-- the values `-g i x` over the nonempty index set `Fin m`.
/-  `strict_feasibility_margin g x` is the finite minimum of the slacks `-g_i(x)`. -/

example : @recovered_2 = @_root_.strict_feasibility_margin := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 [NeZero m]
    (g : Fin m → E → ℝ) (x : E) :
    strict_feasibility_margin g x =
      ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
        (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x) := by
  first
  | exact _root_.strict_feasibility_margin_def
  | exact _root_.strict_feasibility_margin_def (g := g) (x := x)
  | solve | apply _root_.strict_feasibility_margin_def <;> assumption

#print axioms recovered_3

lemma recovered_4 [NeZero m]
    {g : Fin m → E → ℝ} {xBar : E}
    (hgBar : ∀ i : Fin m, g i xBar < 0) :
    0 < strict_feasibility_margin g xBar := by
  first
  | exact _root_.strict_feasibility_margin_pos
  | exact _root_.strict_feasibility_margin_pos (g := g) (xBar := xBar) (hgBar := hgBar)
  | solve | apply _root_.strict_feasibility_margin_pos <;> assumption

#print axioms recovered_4

lemma recovered_5 [NeZero m]
    {g : Fin m → E → ℝ} {xBar : E} (i : Fin m) :
    strict_feasibility_margin g xBar ≤ -g i xBar := by
  first
  | exact _root_.strict_feasibility_margin_le_neg_constraint
  | exact _root_.strict_feasibility_margin_le_neg_constraint (g := g) (xBar := xBar) (i := i)
  | solve | apply _root_.strict_feasibility_margin_le_neg_constraint <;> assumption

#print axioms recovered_5

lemma recovered_6
    [NeZero m]
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ}
    {xBar : E} {lam : Λ}
    (hxBar : xBar ∈ X)
    (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hLam : lam ∈ dual_objective_superlevel_set X f g μ) :
    (∑ i, lam i) ≤ (f xBar - μ) / strict_feasibility_margin g xBar := by
  first
  | exact _root_.sum_le_div_strict_feasibility_margin
  | exact _root_.sum_le_div_strict_feasibility_margin (X := X) (f := f) (g := g) (μ := μ) (xBar := xBar) (lam := lam) (hxBar := hxBar) (hgBar := hgBar) (hLam := hLam)
  | solve | apply _root_.sum_le_div_strict_feasibility_margin <;> assumption

#print axioms recovered_6

lemma recovered_7
    {lam : Λ} (hnonneg : ∀ i : Fin m, 0 ≤ lam i) :
    ‖lam‖ ≤ ∑ i, lam i := by
  first
  | exact _root_.norm_le_sum_coords_of_nonneg
  | exact _root_.norm_le_sum_coords_of_nonneg (lam := lam) (hnonneg := hnonneg)
  | solve | apply _root_.norm_le_sum_coords_of_nonneg <;> assumption

#print axioms recovered_7

theorem recovered_8
    [NeZero m]
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) (xBar : E) (lam : Λ)
    (hxBar : xBar ∈ X)
    (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hLam : lam ∈ dual_objective_superlevel_set X f g μ) :
    ‖lam‖ ≤ (f xBar - μ) / strict_feasibility_margin g xBar := by
  first
  | exact _root_.norm_le_div_strict_feasibility_margin
  | exact _root_.norm_le_div_strict_feasibility_margin (X := X) (f := f) (g := g) (μ := μ) (xBar := xBar) (lam := lam) (hxBar := hxBar) (hgBar := hgBar) (hLam := hLam)
  | solve | apply _root_.norm_le_div_strict_feasibility_margin <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_b6081de57c61990afc52cd63
