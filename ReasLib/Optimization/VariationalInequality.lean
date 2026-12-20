/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine variational inequalities and gap functions

For a feasible set `Q` and an affine operator `B` into the algebraic dual, a solution
`w₀` satisfies `B w₀ (v - w₀) ≥ 0` for all `v ∈ Q`. The gap at `w` is the
supremum of `B v (w - v)` over `v ∈ Q`.

For a monotone affine operator on a convex set with bounded payoff slices, the gap
vanishes exactly at solutions. If a solution exists, the solutions are precisely the
feasible gap minimizers. A solution also gives a saddle point of the payoff and hence
equality of the minimax and maximin values under the stated slice bounds.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 6.
-/

@[expose] public section

open Module LinearMap

universe u

/-- An affine variational inequality problem on a real normed space consists of a bounded,
closed, convex set `Q` and an affine map `B` into the algebraic dual. The bilinear form of
the linear part of `B` is nonnegative on the diagonal. -/
def AffineVariationalInequalityProblem (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Type u :=
  { p : Set E × (E →ᵃ[ℝ] Dual ℝ E) //
    Bornology.IsBounded p.1 ∧ IsClosed p.1 ∧ Convex ℝ p.1 ∧ BilinForm.IsNonneg p.2.linear }

namespace AffineVariationalInequalityProblem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct an affine variational inequality problem from a bounded, closed, convex feasible
set and an affine operator whose linear part is nonnegative on the diagonal. -/
def mk (feasibleSet : Set E) (feasibleSet_bounded : Bornology.IsBounded feasibleSet)
    (feasibleSet_closed : IsClosed feasibleSet) (feasibleSet_convex : Convex ℝ feasibleSet)
    (operator : E →ᵃ[ℝ] Dual ℝ E) (operator_linear_isNonneg : BilinForm.IsNonneg operator.linear) :
    AffineVariationalInequalityProblem E :=
  ⟨(feasibleSet, operator),
    ⟨feasibleSet_bounded, feasibleSet_closed, feasibleSet_convex, operator_linear_isNonneg⟩⟩

/-- The feasible set `Q` of the problem. -/
def feasibleSet (problem : AffineVariationalInequalityProblem E) : Set E :=
  problem.1.1

/-- The feasible set of the problem is bounded. -/
theorem feasibleSet_bounded (problem : AffineVariationalInequalityProblem E) :
    Bornology.IsBounded problem.feasibleSet :=
  problem.2.1

/-- The feasible set of the problem is closed. -/
theorem feasibleSet_closed (problem : AffineVariationalInequalityProblem E) :
    IsClosed problem.feasibleSet :=
  problem.2.2.1

/-- The feasible set of the problem is convex over the reals. -/
theorem feasibleSet_convex (problem : AffineVariationalInequalityProblem E) :
    Convex ℝ problem.feasibleSet :=
  problem.2.2.2.1

/-- The affine operator `B` from the ambient space into its algebraic dual. -/
def operator (problem : AffineVariationalInequalityProblem E) : E →ᵃ[ℝ] Dual ℝ E :=
  problem.1.2

/-- The bilinear form underlying the linear part of the affine operator is nonnegative. -/
theorem operator_linear_isNonneg (problem : AffineVariationalInequalityProblem E) :
    BilinForm.IsNonneg problem.operator.linear :=
  problem.2.2.2.2

/-- Evaluating the linear part of the affine operator on `h` and pairing with `h` gives
a nonnegative real number. -/
theorem linear_nonnegative (problem : AffineVariationalInequalityProblem E) (h : E) :
    0 ≤ problem.operator.linear h h :=
  problem.operator_linear_isNonneg.nonneg h

/-- A point `wStar` solves `VI(Q, B)` when it lies in `Q` and `B wStar` is nonnegative
on the displacement `w - wStar` to each feasible comparison point `w`. -/
def IsSolution (problem : AffineVariationalInequalityProblem E) (wStar : E) : Prop :=
  wStar ∈ problem.feasibleSet ∧ ∀ w ∈ problem.feasibleSet, 0 ≤ problem.operator wStar (w - wStar)

/-- A point solves `VI(Q, B)` exactly when it is feasible and satisfies the defining inequality
against every feasible comparison point. -/
theorem isSolution_iff (problem : AffineVariationalInequalityProblem E) (wStar : E) :
    problem.IsSolution wStar ↔
      wStar ∈ problem.feasibleSet ∧
        ∀ w ∈ problem.feasibleSet, 0 ≤ problem.operator wStar (w - wStar) :=
  Iff.rfl

end AffineVariationalInequalityProblem

namespace VariationalInequality

/-- A point `wstar` solves the affine variational inequality for `Q` and `ℬ + b` when it lies
in `Q` and `ℬ wstar + b` pairs nonnegatively with every feasible displacement `w - wstar`.
Boundedness, closedness, convexity, and monotonicity are separate hypotheses about the problem. -/
def IsSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (ℬ : E →ₗ[ℝ] Module.Dual ℝ E)
    (b : Module.Dual ℝ E) (wstar : E) : Prop :=
  let B : E → Module.Dual ℝ E := fun w => ℬ w + b
  wstar ∈ Q ∧ ∀ w ∈ Q, 0 ≤ B wstar (w - wstar)

/-- The real variational inequality gap at an ambient point `w` is the supremum of
`B v (w - v)` over feasible points `v ∈ Q`. -/
noncomputable def gap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : Set E) (B : E → Module.Dual ℝ E) (w : E) : ℝ :=
  sSup ((fun v => B v (w - v)) '' Q)

/-- The optimal value of gap minimization on `Q` is the infimum of the gap values on `Q`. -/
noncomputable def gapOptimalValue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Q : Set E) (B : E → Module.Dual ℝ E) : ℝ :=
  sInf ((fun w => gap Q B w) '' Q)

/-- Expanding the affine operator `B w = ℬ w + b` against a displacement. -/
private lemma affine_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℬ : E →ₗ[ℝ] Module.Dual ℝ E) (b : Module.Dual ℝ E) (v w : E) :
    let B : E → Module.Dual ℝ E := fun z => ℬ z + b
    (B v - B w) (v - w) = (ℬ (v - w)) (v - w) := by
  intro B
  have hB : B v - B w = ℬ v - ℬ w := by
    ext x
    simp only [B, LinearMap.sub_apply, LinearMap.add_apply]
    ring
  calc
    (B v - B w) (v - w) = (ℬ v - ℬ w) (v - w) := by simp [hB]
    _ = (ℬ (v - w)) (v - w) := by
      simp [map_sub]

/-- For a monotone affine operator, the payoff `B v (wstar - v)` at a solution is nonpositive
for every feasible comparison point `v`. -/
lemma pointwise_gap_le_zero_of_isSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (ℬ : E →ₗ[ℝ] Module.Dual ℝ E)
    (b : Module.Dual ℝ E) (hmono : ∀ h : E, 0 ≤ (ℬ h) h) {wstar : E} :
    let B : E → Module.Dual ℝ E := fun w => ℬ w + b
    IsSolution Q ℬ b wstar →
      ∀ v ∈ Q, B v (wstar - v) ≤ 0 := by
  intro B hVI v hv
  rcases hVI with ⟨_, hVI⟩
  have hBws : 0 ≤ B wstar (v - wstar) := hVI v hv
  have hmono' : 0 ≤ (B v - B wstar) (v - wstar) := by
    have hsub :
        (B v - B wstar) (v - wstar) = (ℬ (v - wstar)) (v - wstar) := by
      exact affine_sub_apply ℬ b v wstar
    have hmono_term : 0 ≤ (ℬ (v - wstar)) (v - wstar) := hmono (v - wstar)
    rw [hsub.symm] at hmono_term
    exact hmono_term
  have hBge : B wstar (v - wstar) ≤ B v (v - wstar) := by
    have h' : 0 ≤ B v (v - wstar) - B wstar (v - wstar) := by
      simpa using hmono'
    linarith
  have hBv_nonneg : 0 ≤ B v (v - wstar) := le_trans hBws hBge
  have hneg : B v (wstar - v) = -B v (v - wstar) := by
    have : wstar - v = -(v - wstar) := by
      abel
    calc
      B v (wstar - v) = B v (-(v - wstar)) := by rw [this]
      _ = -B v (v - wstar) := by
        simp
  have : -B v (v - wstar) ≤ 0 := by
    exact neg_nonpos.mpr hBv_nonneg
  simpa [hneg] using this

/-- The gap at a solution of a monotone affine variational inequality is zero. -/
lemma gap_eq_zero_of_isSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (ℬ : E →ₗ[ℝ] Module.Dual ℝ E)
    (b : Module.Dual ℝ E) (hmono : ∀ h : E, 0 ≤ (ℬ h) h) {wstar : E} :
    let B : E → Module.Dual ℝ E := fun w => ℬ w + b
    IsSolution Q ℬ b wstar →
      gap Q B wstar = 0 := by
  intro B hVI
  have hle : ∀ v ∈ Q, B v (wstar - v) ≤ 0 := by
    simpa [B] using
      (pointwise_gap_le_zero_of_isSolution (Q := Q) (ℬ := ℬ) (b := b) hmono (wstar := wstar) hVI)
  have hne : ((fun v => B v (wstar - v)) '' Q).Nonempty := by
    rcases hVI with ⟨hwQ, _⟩
    refine ⟨B wstar (wstar - wstar), ?_⟩
    refine ⟨wstar, hwQ, by simp⟩
  have hsup_le : sSup ((fun v => B v (wstar - v)) '' Q) ≤ 0 := by
    refine csSup_le hne ?_
    rintro y ⟨v, hv, rfl⟩
    exact hle v hv
  have hbd : BddAbove ((fun v => B v (wstar - v)) '' Q) := by
    refine ⟨0, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    exact hle v hv
  have hsup_ge : 0 ≤ sSup ((fun v => B v (wstar - v)) '' Q) := by
    rcases hVI with ⟨hwQ, _⟩
    have h0 : (0 : ℝ) ∈ ((fun v => B v (wstar - v)) '' Q) := by
      refine ⟨wstar, hwQ, by simp⟩
    exact le_csSup hbd h0
  have hgap : gap Q B wstar =
      sSup ((fun v => B v (wstar - v)) '' Q) := rfl
  apply le_antisymm
  · simpa [hgap] using hsup_le
  · simpa [hgap] using hsup_ge

/-- Nonnegativity of the gap at points of `Q`, assuming boundedness of the image. -/
lemma gap_nonneg_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (B : E → Module.Dual ℝ E) {w : E} (hw : w ∈ Q)
    (hbd : BddAbove ((fun v => B v (w - v)) '' Q)) :
    0 ≤ gap Q B w := by
  have h0 : (0 : ℝ) ∈ ((fun v => B v (w - v)) '' Q) := by
    refine ⟨w, hw, by simp⟩
  have hle : (0 : ℝ) ≤ sSup ((fun v => B v (w - v)) '' Q) := le_csSup hbd h0
  simpa [gap] using hle

/-- A feasible point with zero gap minimizes the gap on `Q` when the feasible payoff images
are bounded above. -/
lemma isMinOn_of_gap_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (B : E → Module.Dual ℝ E) {wstar : E}
    (hbd : ∀ w ∈ Q, BddAbove ((fun v => B v (w - v)) '' Q)) (_hw : wstar ∈ Q)
    (hgap : gap Q B wstar = 0) :
    IsMinOn (gap Q B) Q wstar := by
  refine (isMinOn_iff).2 ?_
  intro w hwQ
  have hnonneg : 0 ≤ gap Q B w :=
    gap_nonneg_of_mem (Q := Q) (B := B) (w := w) hwQ (hbd w hwQ)
  simpa [hgap] using hnonneg

/-- A quadratic inequality with a negative linear coefficient can be made negative on `(0,1]`. -/
private lemma exists_neg_quadratic_on_unitInterval {a b : ℝ} (ha : a < 0) (hb : 0 ≤ b) :
    ∃ α, 0 < α ∧ α ≤ 1 ∧ a * α + b * α ^ 2 < 0 := by
  have ha' : 0 < -a := by linarith
  obtain ⟨α1, hα1pos, hα1lt⟩ := exists_pos_mul_lt ha' b
  let α := min α1 1
  have hαpos : 0 < α := by
    have h1 : 0 < (1 : ℝ) := by norm_num
    exact (lt_min_iff).2 ⟨hα1pos, h1⟩
  have hαle : α ≤ 1 := min_le_right _ _
  have hαle' : α ≤ α1 := min_le_left _ _
  have hmul : b * α < -a := by
    have hmul_le : b * α ≤ b * α1 := by
      exact mul_le_mul_of_nonneg_left hαle' hb
    exact lt_of_le_of_lt hmul_le hα1lt
  have hsum : a + b * α < 0 := by linarith
  have hneg : a * α + b * α ^ 2 < 0 := by
    have hform : a * α + b * α ^ 2 = α * (a + b * α) := by
      ring
    have : α * (a + b * α) < 0 := mul_neg_of_pos_of_neg hαpos hsum
    simpa [hform] using this
  exact ⟨α, hαpos, hαle, hneg⟩

/-- For a monotone affine operator on a convex feasible set with bounded-above payoff images,
a feasible point with zero gap solves the variational inequality. -/
lemma isSolution_of_gap_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (ℬ : E →ₗ[ℝ] Module.Dual ℝ E)
    (b : Module.Dual ℝ E) (hmono : ∀ h : E, 0 ≤ (ℬ h) h) (hconv : Convex ℝ Q)
    (hbd : ∀ w ∈ Q, BddAbove ((fun v => (ℬ v + b) (w - v)) '' Q)) {wstar : E}
    (hw : wstar ∈ Q)
    (hgap : gap Q (fun w => ℬ w + b) wstar = 0) :
    IsSolution Q ℬ b wstar := by
  classical
  let B : E → Module.Dual ℝ E := fun w => ℬ w + b
  refine ⟨hw, ?_⟩
  intro v hv
  by_contra hneg
  have hlt : B wstar (v - wstar) < 0 := lt_of_not_ge hneg
  have hmono_term : 0 ≤ (ℬ (v - wstar)) (v - wstar) := hmono (v - wstar)
  obtain ⟨α, hαpos, hαle, hαneg⟩ :=
    exists_neg_quadratic_on_unitInterval (a := B wstar (v - wstar)) (b := (ℬ (v - wstar)) (v - wstar)) hlt
      hmono_term
  set vα : E := wstar + α • (v - wstar)
  have hαmem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hαpos, hαle⟩
  have hvα : vα ∈ Q := by
    simpa [vα] using hconv.add_smul_sub_mem hw hv hαmem
  have hbd_wstar : BddAbove ((fun u => B u (wstar - u)) '' Q) := by
    simpa [B] using hbd wstar hw
  have hle_gap : B vα (wstar - vα) ≤ gap Q B wstar := by
    have hmem : B vα (wstar - vα) ∈ ((fun u => B u (wstar - u)) '' Q) := by
      exact ⟨vα, hvα, rfl⟩
    exact le_csSup hbd_wstar hmem
  have hgap_le : B vα (wstar - vα) ≤ 0 := by
    have hle_gap' := hle_gap
    rw [hgap] at hle_gap'
    exact hle_gap'
  have hgap_ge : 0 ≤ B vα (vα - wstar) := by
    have hneg' : B vα (vα - wstar) = -B vα (wstar - vα) := by
      have : vα - wstar = -(wstar - vα) := by
        abel
      calc
        B vα (vα - wstar) = B vα (-(wstar - vα)) := by rw [this]
        _ = -B vα (wstar - vα) := by
          simp
    have : 0 ≤ -B vα (wstar - vα) := neg_nonneg.mpr hgap_le
    simpa [hneg'] using this
  have hsub : vα - wstar = α • (v - wstar) := by
    dsimp [vα]
    abel
  have hdecomp :
      B vα (vα - wstar) =
        B wstar (vα - wstar) + (B vα - B wstar) (vα - wstar) := by
    have h' :
        B vα (vα - wstar) - B wstar (vα - wstar) =
          (B vα - B wstar) (vα - wstar) := by
      simp
    linarith
  have hsubB :
      (B vα - B wstar) (vα - wstar) = (ℬ (vα - wstar)) (vα - wstar) := by
    exact affine_sub_apply ℬ b vα wstar
  have hcalc :
      B vα (vα - wstar) =
        α * B wstar (v - wstar) +
          α ^ 2 * (ℬ (v - wstar)) (v - wstar) := by
    calc
      B vα (vα - wstar) =
          B wstar (vα - wstar) + (ℬ (vα - wstar)) (vα - wstar) := by
            simpa [hsubB] using hdecomp
      _ =
          B wstar (α • (v - wstar)) + (ℬ (α • (v - wstar))) (α • (v - wstar)) := by
            simp [hsub]
      _ =
          α * B wstar (v - wstar) +
            α * (α * (ℬ (v - wstar)) (v - wstar)) := by
            simp [map_smul, smul_eq_mul]
      _ =
          α * B wstar (v - wstar) +
            α ^ 2 * (ℬ (v - wstar)) (v - wstar) := by
            ring
  have hcontr : ¬0 ≤ α * B wstar (v - wstar) +
      α ^ 2 * (ℬ (v - wstar)) (v - wstar) := by
    have hneg' :
        α * B wstar (v - wstar) +
            α ^ 2 * (ℬ (v - wstar)) (v - wstar) < 0 := by
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hαneg
    exact not_le_of_gt hneg'
  exact hcontr (by simpa [hcalc] using hgap_ge)

/-- With bounded-above feasible payoff images, every feasible gap minimizer has zero gap
when a zero-gap point exists in `Q`. -/
lemma gap_eq_zero_of_isMinOn_of_exists_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (B : E → Module.Dual ℝ E) {wstar : E}
    (hbd : ∀ w ∈ Q, BddAbove ((fun v => B v (w - v)) '' Q)) (hw : wstar ∈ Q) :
    IsMinOn (gap Q B) Q wstar →
      (∃ w0 ∈ Q, gap Q B w0 = 0) →
        gap Q B wstar = 0 := by
  intro hmin hzero
  rcases hzero with ⟨w0, hw0Q, hgap0⟩
  have hmin' := (isMinOn_iff.mp hmin)
  have hle : gap Q B wstar ≤ gap Q B w0 :=
    hmin' w0 hw0Q
  have hle0 : gap Q B wstar ≤ 0 := by
    simpa [hgap0] using hle
  have hnonneg : 0 ≤ gap Q B wstar :=
    gap_nonneg_of_mem (Q := Q) (B := B) (w := wstar) hw (hbd wstar hw)
  exact le_antisymm hle0 hnonneg

/-- For a monotone affine variational inequality on a convex set with bounded-above payoff
images and an existing solution, a point solves the inequality exactly when it is a feasible
gap minimizer. Every solution has zero gap. -/
theorem isSolution_iff_gap_minimizer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Set E)
    (ℬ : E →ₗ[ℝ] Module.Dual ℝ E) (b : Module.Dual ℝ E) (wstar : E)
    (hmono : ∀ h : E, 0 ≤ (ℬ h) h) (hconv : Convex ℝ Q)
    (hbd : ∀ w ∈ Q, BddAbove ((fun v => (ℬ v + b) (w - v)) '' Q))
    (hex : ∃ w0, IsSolution Q ℬ b w0) :
    let B : E → Module.Dual ℝ E := fun w => ℬ w + b
    (IsSolution Q ℬ b wstar ↔
        wstar ∈ Q ∧ IsMinOn (gap Q B) Q wstar) ∧
      (IsSolution Q ℬ b wstar →
        gap Q B wstar = 0) := by
  classical
  intro B
  refine ⟨?_, ?_⟩
  · constructor
    · intro hVI
      have hgap :
          gap Q B wstar = 0 := by
        simpa [B] using
          (gap_eq_zero_of_isSolution (Q := Q) (ℬ := ℬ) (b := b) hmono
            (wstar := wstar) hVI)
      refine ⟨hVI.1, ?_⟩
      have hbd' : ∀ w ∈ Q, BddAbove ((fun v => B v (w - v)) '' Q) := by
        intro w hw
        simpa [B] using hbd w hw
      exact
        isMinOn_of_gap_eq_zero (Q := Q) (B := B) hbd' hVI.1 hgap
    · intro hmin
      have hbd' : ∀ w ∈ Q, BddAbove ((fun v => B v (w - v)) '' Q) := by
        intro w hw
        simpa [B] using hbd w hw
      have hzero : ∃ w0 ∈ Q, gap Q B w0 = 0 := by
        rcases hex with ⟨w0, hVI0⟩
        refine ⟨w0, hVI0.1, ?_⟩
        simpa [B] using
          (gap_eq_zero_of_isSolution (Q := Q) (ℬ := ℬ) (b := b) hmono
            (wstar := w0) hVI0)
      have hgap : gap Q B wstar = 0 := by
        exact
          gap_eq_zero_of_isMinOn_of_exists_zero (Q := Q) (B := B) hbd' hmin.1
            hmin.2 hzero
      exact
        isSolution_of_gap_eq_zero (Q := Q) (ℬ := ℬ) (b := b) hmono hconv hbd'
          hmin.1 hgap
  · intro hVI
    simpa [B] using
      (gap_eq_zero_of_isSolution (Q := Q) (ℬ := ℬ) (b := b) hmono
        (wstar := wstar) hVI)

/-- A saddle point with bounded images forces the minimax equality by showing both sides are
zero. -/
private lemma minimax_eq_of_saddlePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (B : E → Module.Dual ℝ E) {w0 : E} (hw0 : w0 ∈ Q)
    (hgap_le : ∀ v ∈ Q, B v (w0 - v) ≤ 0) (hgap_ge : ∀ w ∈ Q, 0 ≤ B w0 (w - w0))
    (hbdAbove : ∀ w ∈ Q, BddAbove ((fun v => B v (w - v)) '' Q))
    (hbdBelow : ∀ v ∈ Q, BddBelow ((fun w => B v (w - v)) '' Q)) :
    sInf ((fun w => sSup ((fun v => B v (w - v)) '' Q)) '' Q) =
      sSup ((fun v => sInf ((fun w => B v (w - v)) '' Q)) '' Q) := by
  classical
  set S : Set ℝ := (fun w => sSup ((fun v => B v (w - v)) '' Q)) '' Q
  set T : Set ℝ := (fun v => sInf ((fun w => B v (w - v)) '' Q)) '' Q
  have hS_nonempty : S.Nonempty := by
    refine ⟨sSup ((fun v => B v (w0 - v)) '' Q), ?_⟩
    exact ⟨w0, hw0, rfl⟩
  have hT_nonempty : T.Nonempty := by
    refine ⟨sInf ((fun w => B w0 (w - w0)) '' Q), ?_⟩
    exact ⟨w0, hw0, rfl⟩
  have hS_nonneg : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    intro x hx
    rcases hx with ⟨w, hw, rfl⟩
    have hbd := hbdAbove w hw
    simpa [VariationalInequality.gap] using
      (VariationalInequality.gap_nonneg_of_mem (Q := Q) (B := B) (w := w) hw hbd)
  have hS_inf_ge : (0 : ℝ) ≤ sInf S := by
    refine le_csInf hS_nonempty ?_
    intro x hx
    exact hS_nonneg x hx
  have hS_bddBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    intro x hx
    exact hS_nonneg x hx
  have hsup_w0_le : sSup ((fun v => B v (w0 - v)) '' Q) ≤ 0 := by
    have hne : ((fun v => B v (w0 - v)) '' Q).Nonempty := by
      refine ⟨B w0 (w0 - w0), ?_⟩
      exact ⟨w0, hw0, by simp⟩
    refine csSup_le hne ?_
    intro y hy
    rcases hy with ⟨v, hv, rfl⟩
    exact hgap_le v hv
  have hS_inf_le : sInf S ≤ 0 := by
    have hmem : sSup ((fun v => B v (w0 - v)) '' Q) ∈ S := by
      exact ⟨w0, hw0, rfl⟩
    exact le_trans (csInf_le hS_bddBelow hmem) hsup_w0_le
  have hS_eq : sInf S = 0 := by
    exact le_antisymm hS_inf_le hS_inf_ge
  have hT_le_elem : ∀ x ∈ T, x ≤ 0 := by
    intro x hx
    rcases hx with ⟨v, hv, rfl⟩
    have hbd := hbdBelow v hv
    have hmem : (0 : ℝ) ∈ ((fun w => B v (w - v)) '' Q) := by
      exact ⟨v, hv, by simp⟩
    exact csInf_le hbd hmem
  have hT_le : sSup T ≤ 0 := by
    refine csSup_le hT_nonempty ?_
    intro x hx
    exact hT_le_elem x hx
  have hT_bddAbove : BddAbove T := by
    refine ⟨0, ?_⟩
    intro x hx
    exact hT_le_elem x hx
  have hT_inf_w0_ge : (0 : ℝ) ≤ sInf ((fun w => B w0 (w - w0)) '' Q) := by
    have hne : ((fun w => B w0 (w - w0)) '' Q).Nonempty := by
      refine ⟨B w0 (w0 - w0), ?_⟩
      exact ⟨w0, hw0, by simp⟩
    refine le_csInf hne ?_
    intro y hy
    rcases hy with ⟨w, hw, rfl⟩
    exact hgap_ge w hw
  have hT_sup_ge : (0 : ℝ) ≤ sSup T := by
    have hmem : sInf ((fun w => B w0 (w - w0)) '' Q) ∈ T := by
      exact ⟨w0, hw0, rfl⟩
    have hle :
        sInf ((fun w => B w0 (w - w0)) '' Q) ≤ sSup T :=
      le_csSup hT_bddAbove hmem
    exact le_trans hT_inf_w0_ge hle
  have hT_eq : sSup T = 0 := by
    exact le_antisymm hT_le hT_sup_ge
  have hmain : sInf S = sSup T := hS_eq.trans hT_eq.symm
  simpa [S, T] using hmain

/-- A solution of the monotone affine variational inequality gives a saddle point of the gap
payoff. If the payoff slices are bounded above in the comparison variable and bounded below
in the feasible point variable, the real minimax and maximin values agree. -/
theorem minimax_eq_of_exists_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (ℬ : E →ₗ[ℝ] Module.Dual ℝ E)
    (b : Module.Dual ℝ E) (hmono : ∀ h : E, 0 ≤ (ℬ h) h)
    (hex : ∃ w0, VariationalInequality.IsSolution Q ℬ b w0)
    (hbdAbove : ∀ w ∈ Q, BddAbove ((fun v => (ℬ v + b) (w - v)) '' Q))
    (hbdBelow : ∀ v ∈ Q, BddBelow ((fun w => (ℬ v + b) (w - v)) '' Q)) :
    sInf ((fun w => sSup ((fun v => (ℬ v + b) (w - v)) '' Q)) '' Q) =
      sSup ((fun v => sInf ((fun w => (ℬ v + b) (w - v)) '' Q)) '' Q) := by
  classical
  rcases hex with ⟨w0, hVI⟩
  have hw0 : w0 ∈ Q := hVI.1
  have hgap_ge : ∀ w ∈ Q, 0 ≤ (ℬ w0 + b) (w - w0) := hVI.2
  have hgap_le : ∀ v ∈ Q, (ℬ v + b) (w0 - v) ≤ 0 := by
    simpa using
      (VariationalInequality.pointwise_gap_le_zero_of_isSolution (Q := Q) (ℬ := ℬ) (b := b)
        hmono (wstar := w0) hVI)
  exact
    minimax_eq_of_saddlePoint (Q := Q) (B := fun v => ℬ v + b) (w0 := w0) hw0 hgap_le
      hgap_ge hbdAbove hbdBelow

end VariationalInequality
