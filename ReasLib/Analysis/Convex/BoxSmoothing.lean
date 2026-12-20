/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.RegularizedMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic smoothing over the dual box

The sum of absolute affine residuals has a dual representation over
the coordinate unit box. Its regularized objective subtracts a
quadratic in the dual coordinates with weights given by the norms of
the row functionals. A scalar rescaling lemma converts a quadratic
supremum over the symmetric unit interval to one over the
nonnegative unit interval with a nonnegative linear coefficient.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Pointwise

namespace ReasLib.Analysis.Convex.BoxSmoothing

universe u v

/-- For positive `c`, the supremum of `t * τ - (1 / 2) * μ * c * t ^ 2` on `[-1, 1]`
equals `c` times the supremum of the quadratic on `[0, 1]` with linear coefficient
`|τ| / c` and quadratic coefficient `-μ / 2`. -/
lemma sSup_quadratic_Icc_eq_scaled (μ τ c : ℝ) (hc : 0 < c) :
    sSup
        ((fun t => t * τ - (1 / 2 : ℝ) * μ * c * t ^ (2 : ℕ)) '' Set.Icc (-1 : ℝ) 1) =
      c *
        sSup
          ((fun γ => γ * (|τ| / c) - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ)) '' Set.Icc (0 : ℝ) 1) := by
  classical
  set g : ℝ → ℝ :=
    fun t => t * τ - (1 / 2 : ℝ) * μ * c * t ^ (2 : ℕ)
  set h : ℝ → ℝ :=
    fun t => t * |τ| - (1 / 2 : ℝ) * μ * c * t ^ (2 : ℕ)
  have hBdd_g : BddAbove (g '' Set.Icc (-1 : ℝ) 1) := by
    have hcont : Continuous g := by
      continuity
    simpa using (isCompact_Icc.image hcont).bddAbove
  have hBdd_h : BddAbove (h '' Set.Icc (0 : ℝ) 1) := by
    have hcont : Continuous h := by
      continuity
    simpa using (isCompact_Icc.image hcont).bddAbove
  have hne_g : (g '' Set.Icc (-1 : ℝ) 1).Nonempty := by
    refine ⟨g 0, ?_⟩
    exact ⟨0, by simp, rfl⟩
  have hne_h : (h '' Set.Icc (0 : ℝ) 1).Nonempty := by
    refine ⟨h 0, ?_⟩
    exact ⟨0, by simp, rfl⟩
  have hupper : sSup (g '' Set.Icc (-1 : ℝ) 1) ≤ sSup (h '' Set.Icc (0 : ℝ) 1) := by
    refine csSup_le hne_g ?_
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    have ht' : -1 ≤ t ∧ t ≤ 1 := ht
    have habs : |t| ≤ 1 := (abs_le).2 ht'
    have htabs : |t| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, habs⟩
    have h1 : t * τ ≤ |t| * |τ| := by
      calc
        t * τ ≤ |t * τ| := le_abs_self _
        _ = |t| * |τ| := by simp [abs_mul]
    have h2 : t ^ (2 : ℕ) = |t| ^ (2 : ℕ) := by
      exact (sq_abs t).symm
    have hle : g t ≤ h (|t|) := by
      calc
        g t = t * τ - (1 / 2 : ℝ) * μ * c * t ^ (2 : ℕ) := rfl
        _ = t * τ - (1 / 2 : ℝ) * μ * c * |t| ^ (2 : ℕ) := by
          rw [h2]
        _ ≤ |t| * |τ| - (1 / 2 : ℝ) * μ * c * |t| ^ (2 : ℕ) := by
          exact sub_le_sub_right h1 _
        _ = h (|t|) := rfl
    have hmem : h (|t|) ∈ (h '' Set.Icc (0 : ℝ) 1) := ⟨|t|, htabs, rfl⟩
    exact le_trans hle (le_csSup hBdd_h hmem)
  have hlower : sSup (h '' Set.Icc (0 : ℝ) 1) ≤ sSup (g '' Set.Icc (-1 : ℝ) 1) := by
    refine csSup_le hne_h ?_
    intro y hy
    rcases hy with ⟨s, hs, rfl⟩
    by_cases hτ : 0 ≤ τ
    · have ht : s ∈ Set.Icc (-1 : ℝ) 1 := by
        exact ⟨by linarith [hs.1], hs.2⟩
      have hval : h s = g s := by
        have hτ' : |τ| = τ := abs_of_nonneg hτ
        simp [h, g, hτ', pow_two]
      have hmem : g s ∈ (g '' Set.Icc (-1 : ℝ) 1) := ⟨s, ht, rfl⟩
      exact hval ▸ le_csSup hBdd_g hmem
    · have hτ' : |τ| = -τ := by
        exact abs_of_neg (lt_of_not_ge hτ)
      have ht : (-s) ∈ Set.Icc (-1 : ℝ) 1 := by
        have hs0 : 0 ≤ s := hs.1
        have hs1 : s ≤ 1 := hs.2
        exact ⟨by linarith, by linarith⟩
      have hval : h s = g (-s) := by
        simp [h, g, hτ', pow_two]
      have hmem : g (-s) ∈ (g '' Set.Icc (-1 : ℝ) 1) := ⟨-s, ht, rfl⟩
      exact hval ▸ le_csSup hBdd_g hmem
  have hsup : sSup (g '' Set.Icc (-1 : ℝ) 1) = sSup (h '' Set.Icc (0 : ℝ) 1) :=
    le_antisymm hupper hlower
  -- scale out `c`
  set h' : ℝ → ℝ :=
    fun γ => γ * (|τ| / c) - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ)
  have hrewrite : h = fun γ => c * h' γ := by
    funext γ
    have hc' : c ≠ 0 := ne_of_gt hc
    dsimp [h, h']
    field_simp [hc']
  change sSup (g '' Set.Icc (-1 : ℝ) 1) = c * sSup (h' '' Set.Icc (0 : ℝ) 1)
  rw [hsup, hrewrite]
  change sSup ((fun γ => c • h' γ) '' Set.Icc (0 : ℝ) 1) = _
  rw [← Set.image_image, Set.image_smul]
  simpa only [smul_eq_mul] using
    (Real.sSup_smul_of_nonneg (a := c) hc.le (h' '' Set.Icc (0 : ℝ) 1))

variable {ι : Type v}
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual box `Q₂` consists of Euclidean vectors whose coordinates have absolute
value at most one. Taking `ι = Fin m` gives the box in `ℝ^m`. -/
def dualBox : Set (EuclideanSpace ℝ ι) :=
  {u | ∀ j : ι, |u j| ≤ (1 : ℝ)}

/-- Membership in the dual box is equivalent to the coordinatewise bound `|uⱼ| ≤ 1`. -/
@[simp] theorem mem_dualBox_iff {u : EuclideanSpace ℝ ι} :
    u ∈ dualBox ↔ ∀ j : ι, |u j| ≤ (1 : ℝ) :=
  Iff.rfl

section

variable [Fintype ι]

/-- The weighted quadratic prox-function `d₂(u) = (1 / 2) * ∑ⱼ ‖aⱼ‖ * (uⱼ)^2`
attached to the finite family of continuous linear functionals `a`. -/
def proxFunction (a : ι → StrongDual ℝ E) : EuclideanSpace ℝ ι → ℝ :=
  fun u ↦ (1 / 2 : ℝ) * ∑ j : ι, ‖a j‖ * (u j) ^ (2 : ℕ)

/-- The value of the quadratic prox-function is half the sum of the squared coordinates,
each weighted by the norm of the corresponding row functional. -/
@[simp] theorem proxFunction_apply (a : ι → StrongDual ℝ E) (u : EuclideanSpace ℝ ι) :
    proxFunction a u = (1 / 2 : ℝ) * ∑ j : ι, ‖a j‖ * (u j) ^ (2 : ℕ) :=
  rfl

/-- The affine offset penalty `u ↦ ∑ⱼ bⱼ uⱼ` pairs the offsets `b` with the dual vector. -/
def offsetPenalty (b : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι → ℝ :=
  fun u ↦ ∑ j : ι, b j * u j

/-- The finite row family `a` defines the continuous linear map
`x ↦ (u ↦ ∑ⱼ aⱼ(x) uⱼ)` into the strong dual of the Euclidean coordinate space. -/
def rowMap (a : ι → StrongDual ℝ E) : E →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι) :=
  ∑ j : ι, (a j).smulRight (EuclideanSpace.proj j)

/-- Pairing `rowMap a x` with `u` gives the sum of the row evaluations weighted by
the coordinates of `u`. -/
@[simp] theorem rowMap_apply (a : ι → StrongDual ℝ E) (x : E) (u : EuclideanSpace ℝ ι) :
    rowMap a x u = ∑ j : ι, a j x * u j := by
  simp only [rowMap, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]

/-- The regularized maximand at `x` and `u` is the coordinate pairing of the
row evaluations minus the offsets with `u`, less `μ * proxFunction a u`. -/
@[simp] theorem maximand_apply
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ})
    (x : E) (u : EuclideanSpace ℝ ι) :
    smoothedPrimalObjectiveMaximand (rowMap a) (offsetPenalty b) (proxFunction a) (μ : ℝ) x u =
      (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u := by
  rw [smoothedPrimalObjectiveMaximand, rowMap_apply, offsetPenalty]
  calc
    (∑ j : ι, a j x * u j) - ∑ j : ι, b j * u j - (μ : ℝ) * proxFunction a u
        = (∑ j : ι, (a j x * u j - b j * u j)) - (μ : ℝ) * proxFunction a u := by
            rw [← Finset.sum_sub_distrib]
    _ = (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- For finite rows `a`, Euclidean offsets `b` and a positive parameter `μ`,
the box-smoothed objective is the supremum over the dual unit box of the offset
row pairing penalized by `μ` times the row-norm-weighted quadratic prox-function. -/
abbrev objective
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) : E → ℝ :=
  smoothedPrimalObjective (rowMap a) dualBox 0 (offsetPenalty b) (proxFunction a) (μ : ℝ)

/-- The box-smoothed objective is the regularized primal objective with the row map,
dual unit box, zero primal term, offset penalty and weighted quadratic prox-function. -/
theorem objective_def
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) :
    objective a b μ =
      smoothedPrimalObjective (rowMap a) dualBox 0 (offsetPenalty b) (proxFunction a) (μ : ℝ) :=
  rfl

/-- The value at `x` is the supremum over the dual box of the coordinate sum
`∑ⱼ (aⱼ(x) - bⱼ) uⱼ` minus the quadratic penalty `μ * proxFunction a u`. -/
@[simp] theorem objective_apply
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) (x : E) :
    objective a b μ x =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u) '' dualBox) := by
  rw [objective_def, smoothedPrimalObjective_apply, Pi.zero_apply, zero_add]
  exact congrArg (fun f : EuclideanSpace ℝ ι → ℝ ↦ sSup (f '' dualBox))
    (funext (maximand_apply a b μ x))

end

end ReasLib.Analysis.Convex.BoxSmoothing
