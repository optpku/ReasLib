/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.ExtendedIndicator
import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Data.EReal.Function

/-!
# Optimality for consensus ADMM

For the constraint `x = y`, a KKT triple consists of a common primal point
and a multiplier whose opposite signs give supporting planes for the two
objectives. The module also defines uniqueness of the triple and proves that
the origin is a zero-valued KKT point and primal minimizer for indicators of
sets containing zero and for nonnegative real objectives vanishing at zero.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM

/-- The consensus KKT conditions expressed by feasibility and the two
supporting-hyperplane inequalities with their signed multiplier terms. -/
def IsKKT {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E → EReal) (x y dual : E) : Prop :=
  x = y ∧
    (∀ z, f x + ((inner ℝ (-dual) (z - x) : ℝ) : EReal) ≤ f z) ∧
    ∀ z, g y + ((inner ℝ dual (z - y) : ℝ) : EReal) ≤ g z

/-- The consensus KKT predicate exposes feasibility and both signed support inequalities. -/
theorem kkt_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → EReal} {x y dual : E} :
    IsKKT f g x y dual ↔
      x = y ∧
        (∀ z, f x + ((inner ℝ (-dual) (z - x) : ℝ) : EReal) ≤ f z) ∧
        ∀ z, g y + ((inner ℝ dual (z - y) : ℝ) : EReal) ≤ g z := by
  -- Unfolding `IsKKT` exposes exactly the stated feasibility and support conditions.
  rfl

/-- A consensus KKT triple is unique when every other KKT triple agrees in all
three components. -/
def IsUniqueKKT {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E → EReal) (x y dual : E) : Prop :=
  IsKKT f g x y dual ∧
    ∀ x' y' dual', IsKKT f g x' y' dual' → x' = x ∧ y' = y ∧ dual' = dual

/-- Unique KKT status is the KKT property together with componentwise uniqueness. -/
theorem uniqueKKT_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → EReal} {x y dual : E} :
    IsUniqueKKT f g x y dual ↔
      IsKKT f g x y dual ∧
        ∀ x' y' dual', IsKKT f g x' y' dual' → x' = x ∧ y' = y ∧ dual' = dual := by
  rfl

/-- A unique KKT triple is in particular a KKT triple. -/
theorem IsUniqueKKT.isKKT {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → EReal} {x y dual : E} (h : IsUniqueKKT f g x y dual) :
    IsKKT f g x y dual := by
  exact h.1

/-- A point minimizes the consensus primal objective `z ↦ f z + g z`. -/
def IsPrimalMinimizer {E : Type u} (f g : E → EReal) (z : E) : Prop :=
  ∀ w, f z + g z ≤ f w + g w

/-- Primal minimality is the universal objective-value inequality. -/
theorem primalMinimizer_iff {E : Type u} {f g : E → EReal} {z : E} :
    IsPrimalMinimizer f g z ↔ ∀ w, f z + g z ≤ f w + g w := by
  -- Unfolding `IsPrimalMinimizer` yields the same universal inequality.
  rfl

/-- Indicators of two sets containing the origin make the origin a KKT point
and a primal minimizer of value zero. -/
theorem indicator_origin_optimality {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X Y : Set E} (zero_mem_X : 0 ∈ X)
    (zero_mem_Y : 0 ∈ Y) :
    IsKKT (_root_.extendedIndicator X) (_root_.extendedIndicator Y) 0 0 0 ∧
      IsPrimalMinimizer (_root_.extendedIndicator X) (_root_.extendedIndicator Y) 0 ∧
      _root_.extendedIndicator X 0 + _root_.extendedIndicator Y 0 = 0 := by
  -- At the zero multiplier, each KKT inequality is just nonnegativity of an
  -- indicator, handled separately on and off its feasible set.
  have kkt : IsKKT (_root_.extendedIndicator X) (_root_.extendedIndicator Y) 0 0 0 := by
    rw [kkt_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro z
      by_cases z_mem : z ∈ X
      · simp [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_mem z_mem]
      · simp [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_not_mem z_mem]
    · intro z
      by_cases z_mem : z ∈ Y
      · simp [_root_.extendedIndicator_of_mem zero_mem_Y, _root_.extendedIndicator_of_mem z_mem]
      · simp [_root_.extendedIndicator_of_mem zero_mem_Y, _root_.extendedIndicator_of_not_mem z_mem]
  -- The same membership split proves global primal minimality.
  have primal : IsPrimalMinimizer (_root_.extendedIndicator X) (_root_.extendedIndicator Y) 0 := by
    rw [primalMinimizer_iff]
    intro z
    by_cases z_mem_X : z ∈ X
    · by_cases z_mem_Y : z ∈ Y
      · simp [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_mem zero_mem_Y,
          _root_.extendedIndicator_of_mem z_mem_X, _root_.extendedIndicator_of_mem z_mem_Y]
      · simp [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_mem zero_mem_Y,
          _root_.extendedIndicator_of_mem z_mem_X, _root_.extendedIndicator_of_not_mem z_mem_Y]
    · by_cases z_mem_Y : z ∈ Y
      · simp [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_mem zero_mem_Y,
          _root_.extendedIndicator_of_not_mem z_mem_X, _root_.extendedIndicator_of_mem z_mem_Y]
      · simp [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_mem zero_mem_Y,
          _root_.extendedIndicator_of_not_mem z_mem_X, _root_.extendedIndicator_of_not_mem z_mem_Y]
  -- Both finite branches are zero at the origin.
  have value : _root_.extendedIndicator X 0 + _root_.extendedIndicator Y 0 = 0 := by
    rw [_root_.extendedIndicator_of_mem zero_mem_X, _root_.extendedIndicator_of_mem zero_mem_Y]
    exact add_zero 0
  exact ⟨kkt, primal, value⟩

/-- Nonnegative real objectives that vanish at the origin have the origin as
a zero-valued KKT point and a primal minimizer after lifting to `EReal`. -/
lemma ofRealOriginOptimality
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E → ℝ) (f_zero : f 0 = 0) (g_zero : g 0 = 0)
    (f_nonneg : ∀ z, 0 ≤ f z) (g_nonneg : ∀ z, 0 ≤ g z) :
    IsKKT (f.toEReal) (g.toEReal) 0 0 0 ∧
      f.toEReal 0 + g.toEReal 0 = 0 ∧
      IsPrimalMinimizer (f.toEReal) (g.toEReal) 0 := by
  -- At zero multiplier, the KKT inequalities reduce to the two supplied
  -- nonnegativity inequalities.
  have kkt : IsKKT (f.toEReal) (g.toEReal) 0 0 0 := by
    rw [kkt_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro z
      simp only [Function.toEReal_apply, f_zero, neg_zero, inner_zero_left, EReal.coe_zero, zero_add]
      exact EReal.coe_nonneg.mpr (f_nonneg z)
    · intro z
      simp only [Function.toEReal_apply, g_zero, inner_zero_left, EReal.coe_zero, zero_add]
      exact EReal.coe_nonneg.mpr (g_nonneg z)
  -- Both lifted objectives retain their zero value at the origin.
  have value : f.toEReal 0 + g.toEReal 0 = 0 := by
    simp only [Function.toEReal_apply, f_zero, g_zero, EReal.coe_zero, add_zero]
  -- The sum of the two nonnegative objectives cannot improve on zero.
  have primal : IsPrimalMinimizer (f.toEReal) (g.toEReal) 0 := by
    rw [primalMinimizer_iff]
    intro z
    simpa only [Function.toEReal_apply, f_zero, g_zero, EReal.coe_zero, zero_add,
      ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] using
        add_nonneg (f_nonneg z) (g_nonneg z)
  exact ⟨kkt, value, primal⟩

end ConsensusADMM
