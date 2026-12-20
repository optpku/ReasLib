/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Choose

/-!
# Bounded functions and the supremum norm

Finite pointwise sums preserve boundedness for maps into normed additive groups
and preserve continuity for maps between the spaces considered here. For a
real-valued function, boundedness is equivalent to a uniform bound on its
absolute values. The supremum norm is the supremum of those absolute values.
It bounds each one and vanishes on the empty domain.

## References

* Terence Tao, *Analysis II*, Section 3.5.
-/

@[expose] public section

namespace ReasLib

/-- The pointwise sum of a finite indexed family of functions. -/
def finiteSumRealFunctions {X : Type*} {N : ℕ} (f : Fin N → X → ℝ) : X → ℝ :=
  fun x => Finset.univ.sum (fun i => f i x)

/-- A finite family of bounded maps admits a family of centers and bounds. -/
private lemma chooseCentersAndBounds
    {X Y : Type*} [PseudoMetricSpace Y]
    {n : ℕ} (f : Fin n → X → Y)
    (hfb : ∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) :
    ∃ c : Fin n → Y, ∃ B : Fin n → ℝ, ∀ i x, dist (f i x) (c i) ≤ B i := by
  classical
  choose c hc using hfb
  choose B hB using hc
  refine ⟨c, B, ?_⟩
  intro i x
  exact hB i x

/-- The pointwise sum of a finite family of bounded maps into a normed additive group is bounded. -/
theorem finiteSum_boundedFunctions
    {X Y : Type*} [NormedAddCommGroup Y]
    {n : ℕ} (f : Fin n → X → Y)
    (hfb : ∀ i, ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f i x) y0 ≤ M) :
    ∃ y0 : Y, ∃ M : ℝ, ∀ x : X,
      dist (Finset.univ.sum (fun i => f i x)) y0 ≤ M := by
  classical
  rcases chooseCentersAndBounds f hfb with ⟨c, B, hcB⟩
  let y0 : Y := Finset.univ.sum (fun i => c i)
  let M : ℝ := Finset.univ.sum (fun i => max (B i) 0)
  refine ⟨y0, M, ?_⟩
  intro x
  have h1 :
      dist (Finset.univ.sum (fun i => f i x)) (Finset.univ.sum (fun i => c i))
        ≤ Finset.univ.sum (fun i => dist (f i x) (c i)) :=
    dist_sum_sum_le Finset.univ (fun i => f i x) (fun i => c i)
  have h2 :
      Finset.univ.sum (fun i => dist (f i x) (c i))
        ≤ Finset.univ.sum (fun i => max (B i) 0) :=
    Finset.sum_le_sum (fun i _ => le_trans (hcB i x) (le_max_left _ _))
  have h3 :
      dist (Finset.univ.sum (fun i => f i x)) (Finset.univ.sum (fun i => c i))
        ≤ Finset.univ.sum (fun i => max (B i) 0) :=
    le_trans h1 h2
  simpa [y0, M] using h3

/-- A finite pointwise sum of continuous functions is continuous. -/
theorem finiteSum_continuousFunctions
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (f : Fin n → X → Y) (hfc : ∀ i, Continuous (f i)) :
    Continuous (fun x => Finset.univ.sum (fun i => f i x)) := by
  refine continuous_finsetSum (s := Finset.univ) ?_
  intro i hi
  exact hfc i

/-- A real-valued function is bounded when its absolute values have a nonnegative uniform bound. -/
def IsBoundedRealFunction {X : Type*} (f : X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M

/-- The supremum norm of a bounded real-valued function is the supremum of its absolute values,
with value zero on the empty domain. -/
noncomputable def supNorm {X : Type*} (f : {f : X → ℝ // IsBoundedRealFunction f}) : ℝ :=
  sSup (Set.range fun x => |f.1 x|)

/-- The absolute values of a bounded real-valued function form a set bounded above. -/
lemma bddAbove_range_abs {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) :
    BddAbove (Set.range (fun x : X => |f.1 x|)) := by
  rcases f.2 with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact hM x

/-- Every absolute value of a bounded real-valued function is at most its supremum norm. -/
lemma abs_le_supNorm {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) (x : X) :
    |f.1 x| ≤ supNorm f := by
  have hbdd : BddAbove (Set.range (fun x : X => |f.1 x|)) :=
    bddAbove_range_abs f
  have hx : |f.1 x| ∈ Set.range (fun x : X => |f.1 x|) := by
    exact ⟨x, rfl⟩
  have hle : |f.1 x| ≤ sSup (Set.range (fun x : X => |f.1 x|)) :=
    le_csSup hbdd hx
  simpa [supNorm] using hle

/-- The supremum norm of a bounded real-valued function is nonnegative. -/
theorem supNorm_nonneg {X : Type*}
    (f : {f : X → ℝ // IsBoundedRealFunction f}) :
    0 ≤ supNorm f := by
  apply Real.sSup_nonneg
  rintro y ⟨x, rfl⟩
  exact abs_nonneg _

/-- The supremum norm of a bounded real-valued function on an empty domain is zero. -/
theorem supNorm_eq_zero_of_isEmpty {X : Type*} [IsEmpty X]
    (f : {f : X → ℝ // IsBoundedRealFunction f}) : supNorm f = 0 := by
  simp [supNorm, Set.range_eq_empty]

/-- A real-valued function has a nonnegative absolute-value bound exactly when its range is bounded. -/
theorem isBoundedRealFunction_iff_isBounded_range {X : Type*} (f : X → ℝ) :
    IsBoundedRealFunction f ↔ Bornology.IsBounded (Set.range f) := by
  rw [isBounded_iff_forall_norm_le (s := Set.range f)]
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa only [Real.norm_eq_abs] using hM x
  · rintro ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro x
    have hx : |f x| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM (f x) ⟨x, rfl⟩
    exact hx.trans (le_max_left _ _)

end ReasLib
