/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Sublinear
public import ReasLib.Analysis.OneVariable.PiecewiseAffine.Breakpoints
public import ReasLib.Analysis.SpecialFunctions.PeriodicExtension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Breakpoint tests for symmetry and subadditivity

For a continuous, nonnegative, 1-periodic function `π` with `π 0 = 0` that is
piecewise affine on the unit interval, checking `π r + π (-f - r) = 1` at the
intrinsic breakpoints gives symmetry everywhere. With symmetry established, it
suffices to check subadditivity at breakpoint pairs where `π` is locally convex
at both coordinates. The proof uses periodicity and reflection to move a
subadditivity violation to such a pair.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.5.
-/

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming.GomoryGroup

variable {f : ℝ} {π : ℝ → ℝ}

/-- The symmetry mate of `r` for shift `f` is the representative of `-f - r` in `[0, 1)`. -/
noncomputable def symmetryMate (f r : ℝ) : ℝ :=
  Int.fract (-f - r)

/-- Every symmetry mate lies in `[0, 1]`. -/
theorem symmetryMate_mem_unitInterval (f r : ℝ) :
    symmetryMate f r ∈ Set.Icc (0 : ℝ) 1 := by
  -- The mate is defined as a fractional part, so it stays in the fundamental domain.
  constructor
  · simp [symmetryMate]
  · simpa [symmetryMate] using le_of_lt (Int.fract_lt_one (-f - r))

/-- A 1-periodic function takes the same value at the symmetry mate of `r` and at `-f - r`. -/
theorem periodic_eval_symmetryMate
    (hperiodic : Function.Periodic π 1) (f r : ℝ) :
    π (symmetryMate f r) = π (-f - r) := by
  -- Reduce `-f-r` to its fractional part inside the unit interval.
  have hshift : π (-f - r) = π (Int.fract (-f - r)) := by
    calc
      π (-f - r) = π (Int.fract (-f - r) + (Int.floor (-f - r) : ℝ)) := by
        rw [Int.fract_add_floor]
      _ = π (Int.fract (-f - r)) := by
        simpa using (hperiodic.int_mul (Int.floor (-f - r)) (Int.fract (-f - r)))
  simpa [symmetryMate] using hshift.symm

/-- For a 1-periodic function, reflecting the symmetry mate of `r` about the same shift recovers
the value at `r`. -/
theorem periodic_eval_neg_add_symmetryMate
    (hperiodic : Function.Periodic π 1) (f r : ℝ) :
    π (-f - symmetryMate f r) = π r := by
  -- Rewrite the companion point as `r` translated by an integer period.
  have hdecomp : -f - symmetryMate f r = r + (Int.floor (-f - r) : ℝ) := by
    dsimp [symmetryMate]
    linarith [Int.fract_add_floor (-f - r)]
  calc
    π (-f - symmetryMate f r) = π (r + (Int.floor (-f - r) : ℝ)) := by rw [hdecomp]
    _ = π r := by
      simpa [add_assoc, add_left_comm, add_comm] using
        (hperiodic.int_mul (Int.floor (-f - r)) r)

/-- Applying the symmetry mate twice recovers any point of `[0, 1)`. -/
theorem symmetryMate_symmetryMate_eq_self
    (f x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    symmetryMate f (symmetryMate f x) = x := by
  -- The second application only adds back the integer translation used in the first fractional
  -- part reduction, so the remaining fractional part is just `x`.
  have hdecomp : -f - symmetryMate f x = x + (Int.floor (-f - x) : ℝ) := by
    dsimp [symmetryMate]
    linarith [Int.fract_add_floor (-f - x)]
  rw [symmetryMate, hdecomp, Int.fract_add_intCast]
  simp [Int.fract_eq_self.2 hx]

/-- A 1-periodic function takes the same value at `a + symmetryMate (f + a) b` and `-f - b`. -/
private theorem periodic_eval_add_symmetryMate
    (hperiodic : Function.Periodic π 1) (f a b : ℝ) :
    π (a + symmetryMate (f + a) b) = π (-f - b) := by
  -- The sum `a + symmetryMate (f+a) b` differs from `-f-b` by an integer translate.
  have hdecomp :
      a + symmetryMate (f + a) b = -f - b - (Int.floor (-f - a - b) : ℝ) := by
    have hfract :
        Int.fract (-f - a - b) = -f - a - b - (Int.floor (-f - a - b) : ℝ) := by
      linarith [Int.fract_add_floor (-f - a - b)]
    have harg : -((f + a)) - b = -f - a - b := by ring
    calc
      a + symmetryMate (f + a) b = a + Int.fract (-f - a - b) := by
        rw [symmetryMate, harg]
      _ = a + (-f - a - b - (Int.floor (-f - a - b) : ℝ)) := by rw [hfract]
      _ = -f - b - (Int.floor (-f - a - b) : ℝ) := by ring
  have hshift :
      π (-f - b) = π (-f - b - (Int.floor (-f - a - b) : ℝ)) := by
    calc
      π (-f - b) =
          π ((-f - b - (Int.floor (-f - a - b) : ℝ)) + (Int.floor (-f - a - b) : ℝ)) := by
            ring
      _ = π (-f - b - (Int.floor (-f - a - b) : ℝ)) := by
        simpa using
          (hperiodic.int_mul (Int.floor (-f - a - b))
            (-f - b - (Int.floor (-f - a - b) : ℝ)))
  rw [hdecomp]
  exact hshift.symm

/-- When the symmetry mate of `x` stays away from the boundary values `0` and `1`, the map `r ↦
symmetryMate f r` is affine near `x`. -/
private lemma symmetryMate_hasAffineOpenInterval {f x : ℝ}
    (hmate : symmetryMate f x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ a b c : ℝ, a < x ∧ x < b ∧
      Set.EqOn (symmetryMate f) (fun y ↦ -y + c) (Set.Ioo a b) := by
  let n : ℤ := Int.floor (-f - x)
  have hx_left : -f - ((n + 1 : ℤ) : ℝ) < x := by
    have hupper : -f - x < ((n + 1 : ℤ) : ℝ) := by
      simp [n]
    linarith
  have hx_right : x < -f - (n : ℝ) := by
    have hfloor_lt : (n : ℝ) < -f - x := by
      have hnot_int : -f - x ∉ Set.range (fun z : ℤ ↦ (z : ℝ)) := by
        intro hmem
        have hfract_zero : symmetryMate f x = 0 := by
          rcases hmem with ⟨z, hz⟩
          simpa [symmetryMate, hz] using (Int.fract_intCast z : Int.fract (z : ℝ) = 0)
        exact (lt_irrefl (0 : ℝ)) (by simpa [hfract_zero] using hmate.1)
      simpa [n] using (Int.floor_lt_self_iff (a := -f - x)).2 hnot_int
    linarith
  refine ⟨-f - ((n + 1 : ℤ) : ℝ), -f - (n : ℝ), -f - (n : ℝ), hx_left, hx_right, ?_⟩
  intro y hy
  have hy_floor : Int.floor (-f - y) = n := by
    have hlower : (n : ℝ) ≤ -f - y := by
      linarith [hy.2]
    have hupper : -f - y < ((n + 1 : ℤ) : ℝ) := by
      linarith [hy.1]
    exact (Int.floor_eq_iff (a := -f - y) (z := n)).2
      ⟨hlower, by simpa [Int.cast_add, Int.cast_one] using hupper⟩
  -- On this interval the floor is fixed, so the fractional part becomes one affine formula.
  rw [symmetryMate, Int.fract, hy_floor]
  ring

/-- For a 1-periodic function with a piecewise-affine witness on `[0, 1]`, the reflected sum is
affine on an open interval around an interior point when both the point and its symmetry mate
lie outside the intrinsic breakpoint set. -/
private lemma symmetryDefect_hasAffineOpenInterval
    (hperiodic : Function.Periodic π 1) (hpiece : PiecewiseLinearOnInterval 0 1 π)
    {f x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hnotx : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π x)
    (hnotmate : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate f x)) :
    ∃ a b m c : ℝ, a < x ∧ x < b ∧
      Set.EqOn (fun y ↦ π y + π (-f - y)) (fun y ↦ m * y + c) (Set.Ioo a b) := by
  rcases PiecewiseLinearOnInterval.hasAffineOpenInterval_of_not_isUnitBreakpoint (π := π) hpiece hx hnotx with
    ⟨u₁, v₁, m₁, c₁, hu₁, hv₁, hπx⟩
  have hmate_unit : symmetryMate f x ∈ Set.Icc (0 : ℝ) 1 := symmetryMate_mem_unitInterval f x
  have hmate_inner : symmetryMate f x ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne hmate_unit.1 ?_
      intro hzero
      exact hnotmate (Or.inl hzero.symm)
    · refine lt_of_le_of_ne hmate_unit.2 ?_
      intro hone
      exact hnotmate (Or.inr <| Or.inl hone)
  rcases PiecewiseLinearOnInterval.hasAffineOpenInterval_of_not_isUnitBreakpoint (π := π) hpiece hmate_inner hnotmate with
    ⟨u₂, v₂, m₂, c₂, hu₂, hv₂, hπmate⟩
  rcases symmetryMate_hasAffineOpenInterval (f := f) hmate_inner with
    ⟨u₃, v₃, c₃, hu₃, hv₃, hsym⟩
  have hmate_eq : symmetryMate f x = -x + c₃ := hsym ⟨hu₃, hv₃⟩
  let L : ℝ := max u₁ (max u₃ (c₃ - v₂))
  let U : ℝ := min v₁ (min v₃ (c₃ - u₂))
  have hLx : L < x := by
    dsimp [L]
    refine max_lt hu₁ ?_
    refine max_lt hu₃ ?_
    linarith [hv₂, hmate_eq]
  have hxU : x < U := by
    dsimp [U]
    refine lt_min hv₁ ?_
    refine lt_min hv₃ ?_
    linarith [hu₂, hmate_eq]
  refine ⟨L, U, m₁ - m₂, c₁ + m₂ * c₃ + c₂, hLx, hxU, ?_⟩
  -- Rewrite the second summand through the affine symmetry mate and then combine both affine
  -- descriptions into one affine formula for the defect.
  intro y hy
  have hy₁ : y ∈ Set.Ioo u₁ v₁ := by
    constructor
    · exact lt_of_le_of_lt (le_max_left _ _) hy.1
    · exact lt_of_lt_of_le hy.2 (min_le_left _ _)
  have hy₃ : y ∈ Set.Ioo u₃ v₃ := by
    constructor
    · exact lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_max_right _ _)) hy.1
    · exact lt_of_lt_of_le hy.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hy₂ : -y + c₃ ∈ Set.Ioo u₂ v₂ := by
    constructor
    · have hy_upper : y < c₃ - u₂ := by
        exact lt_of_lt_of_le hy.2 (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    · have hy_lower : c₃ - v₂ < y := by
        have hL_le : c₃ - v₂ ≤ L := by
          dsimp [L]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact lt_of_le_of_lt hL_le hy.1
      linarith
  have hperiod : π (-f - y) = π (symmetryMate f y) := by
    simpa using (periodic_eval_symmetryMate hperiodic f y).symm
  change π y + π (-f - y) = (m₁ - m₂) * y + (c₁ + m₂ * c₃ + c₂)
  rw [hperiod]
  rw [hπx hy₁, hsym hy₃, hπmate hy₂]
  ring

/-- For a 1-periodic function with a piecewise-affine witness on `[0, 1]`, the reflected sum is
affine on a convex neighborhood of an interior point when both the point and its symmetry mate
lie outside the intrinsic breakpoint set. -/
private lemma symmetryDefect_hasAffineNeighborhood
    (hperiodic : Function.Periodic π 1) (hpiece : PiecewiseLinearOnInterval 0 1 π)
    {f x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hnotx : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π x)
    (hnotmate : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate f x)) :
    ∃ s : Set ℝ, s ∈ nhds x ∧ Convex ℝ s ∧
      ∃ m c : ℝ, Set.EqOn (fun y ↦ π y + π (-f - y)) (fun y ↦ m * y + c) s := by
  -- Repackage the explicit affine interval into the neighborhood-based form used later.
  rcases symmetryDefect_hasAffineOpenInterval (π := π) hperiodic hpiece hx hnotx hnotmate with
    ⟨a, b, m, c, hax, hxb, hEq⟩
  refine ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds ⟨hax, hxb⟩, convex_Ioo _ _, m, c, hEq⟩

/-- For a 1-periodic function, the symmetry equation at the checkpoints of a piecewise-affine
witness holds also at their symmetry mates. -/
theorem symmetry_at_mate_of_checkpoint
    (hperiodic : Function.Periodic π 1) (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm_checkpoints :
      ∀ ⦃r : ℝ⦄, r ∈ PiecewiseLinearOnInterval.breakpointCheckpoints hpiece → π r + π (-f - r) = 1)
    {r : ℝ} (hr : r ∈ PiecewiseLinearOnInterval.breakpointCheckpoints hpiece) :
    π (symmetryMate f r) + π (-f - symmetryMate f r) = 1 := by
  -- Move the shifted checkpoint back to the original checkpoint by periodicity.
  calc
    π (symmetryMate f r) + π (-f - symmetryMate f r)
        = π (-f - r) + π r := by
            rw [periodic_eval_symmetryMate hperiodic f r]
            rw [periodic_eval_neg_add_symmetryMate hperiodic f r]
    _ = 1 := by simpa [add_comm] using h_symm_checkpoints hr

/-- For a 1-periodic function, the symmetry equation at intrinsic unit-interval breakpoints
holds also at their symmetry mates. -/
theorem symmetry_at_mate_of_breakpoint
    (hperiodic : Function.Periodic π 1)
    (h_symm_checkpoints :
      ∀ ⦃r : ℝ⦄, PiecewiseLinearOnInterval.IsUnitBreakpoint π r → π r + π (-f - r) = 1)
    {r : ℝ} (hr : PiecewiseLinearOnInterval.IsUnitBreakpoint π r) :
    π (symmetryMate f r) + π (-f - symmetryMate f r) = 1 := by
  -- Rewrite the shifted evaluation back to the original intrinsic breakpoint.
  calc
    π (symmetryMate f r) + π (-f - symmetryMate f r)
        = π (-f - r) + π r := by
            rw [periodic_eval_symmetryMate hperiodic f r]
            rw [periodic_eval_neg_add_symmetryMate hperiodic f r]
    _ = 1 := by simpa [add_comm] using h_symm_checkpoints hr

/-- The scalar subadditivity defect `π a + π b - π (a + b)`. -/
def subadditivityDefect (π : ℝ → ℝ) (a b : ℝ) : ℝ :=
  π a + π b - π (a + b)

/-- For a 1-periodic function satisfying the symmetry equation, replacing either coordinate of
`(a, b)` by the symmetry mate of `b` for shift `f + a` preserves the subadditivity defect. -/
theorem subadditivityDefect_transport
    (hperiodic : Function.Periodic π 1) (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1)
    (a b : ℝ) :
    let t := symmetryMate (f + a) b
    subadditivityDefect π a b = subadditivityDefect π a t ∧
      subadditivityDefect π a b = subadditivityDefect π t b := by
  let t : ℝ := symmetryMate (f + a) b
  have ht : π t = π (-f - a - b) := by
    simpa [t, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      periodic_eval_symmetryMate hperiodic (f + a) b
  have hat : π (a + t) = π (-f - b) := by
    simpa [t, add_assoc, add_left_comm, add_comm] using
      periodic_eval_add_symmetryMate hperiodic f a b
  have hswap : symmetryMate (f + a) b = symmetryMate (f + b) a := by
    rw [symmetryMate, symmetryMate]
    congr 1
    ring
  have htb : π (t + b) = π (-f - a) := by
    simpa [t, hswap, add_assoc, add_left_comm, add_comm] using
      periodic_eval_add_symmetryMate hperiodic f b a
  constructor
  · -- Replace `π b` and `π (a + b)` using symmetry, then normalize the transported defect.
    calc
      subadditivityDefect π a b
          = π a + (1 - π (-f - b)) - (1 - π (-f - a - b)) := by
              have hb' : π b = 1 - π (-f - b) := by linarith [h_symm b]
              have hab' : π (a + b) = 1 - π (-f - a - b) := by
                simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                  (show π (a + b) = 1 - π (-f - (a + b)) by linarith [h_symm (a + b)])
              rw [subadditivityDefect, hb', hab']
      _ = π a + π (-f - a - b) - π (-f - b) := by ring
      _ = π a + π t - π (a + t) := by rw [ht, hat]
      _ = subadditivityDefect π a t := by rw [subadditivityDefect]
  · -- The same normalization works after transporting the first variable instead.
    calc
      subadditivityDefect π a b
          = (1 - π (-f - a)) + π b - (1 - π (-f - a - b)) := by
              have ha' : π a = 1 - π (-f - a) := by linarith [h_symm a]
              have hab' : π (a + b) = 1 - π (-f - a - b) := by
                simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                  (show π (a + b) = 1 - π (-f - (a + b)) by linarith [h_symm (a + b)])
              rw [subadditivityDefect, ha', hab']
      _ = π (-f - a - b) + π b - π (-f - a) := by ring
      _ = π t + π b - π (t + b) := by rw [ht, htb]
      _ = subadditivityDefect π t b := by rw [subadditivityDefect]

/-- For a continuous function `π`, the subadditivity defect with fixed first coordinate is
continuous in the second coordinate. -/
lemma continuous_subadditivityDefect_secondSlice
    (hcontinuous : Continuous π) (a : ℝ) :
    Continuous (fun y : ℝ ↦ subadditivityDefect π a y) := by
  -- The slice is built from `π` by addition with a constant and translation.
  have hconst : Continuous fun _ : ℝ ↦ π a := continuous_const
  have hsum : Continuous fun y : ℝ ↦ π (a + y) :=
    hcontinuous.comp (continuous_const.add continuous_id)
  exact (hconst.add hcontinuous).sub hsum

/-- The scalar subadditivity defect is symmetric in its two arguments. -/
lemma subadditivityDefect_comm (a b : ℝ) :
    subadditivityDefect π a b = subadditivityDefect π b a := by
  -- The formula only depends on `a + b`, so swapping the arguments changes nothing.
  simp [subadditivityDefect, add_comm]

/-- For a symmetric 1-periodic function with a piecewise-affine witness on the unit interval, a
defect slice is affine near an interior point if both it and its transported mate lie outside
the intrinsic breakpoint set. -/
private lemma subadditivityDefectOnSecondSlice_hasAffineOpenInterval
    (hperiodic : Function.Periodic π 1) (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1)
    {a x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hnotx : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π x)
    (hnotmate : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate (f + a) x)) :
    ∃ u v m c : ℝ, u < x ∧ x < v ∧
      Set.EqOn (fun y ↦ subadditivityDefect π a y) (fun y ↦ m * y + c) (Set.Ioo u v) := by
  rcases symmetryDefect_hasAffineOpenInterval (π := π) hperiodic hpiece
      (f := f + a) hx hnotx hnotmate with
    ⟨u, v, m, c, hux, hxv, hEq⟩
  refine ⟨u, v, m, c + (π a - 1), hux, hxv, ?_⟩
  -- Rewrite the `π (a + y)` term through the symmetry identity, then absorb the constant `π a`.
  intro y hy
  have hsymm_eval : π (a + y) = 1 - π (-f - a - y) := by
    have hbase := h_symm (a + y)
    have hbase' : π (a + y) + π (-f - a - y) = 1 := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hbase
    linarith
  have haff : π y + π (-f - a - y) = m * y + c := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hEq hy
  calc
    subadditivityDefect π a y = π a + π y - π (a + y) := by rw [subadditivityDefect]
    _ = π y + π (-f - a - y) + (π a - 1) := by rw [hsymm_eval]; ring
    _ = m * y + c + (π a - 1) := by rw [haff]
    _ = m * y + (c + (π a - 1)) := by ring

/-- A function that agrees with an affine formula near a local extremum is constant on an open
interval containing that extremum. -/
private lemma affinePlateauOfLocalExtremum
    {g : ℝ → ℝ} {u x v m c : ℝ}
    (hu : u < x) (hv : x < v)
    (hEq : Set.EqOn g (fun y ↦ m * y + c) (Set.Ioo u v))
    (hExt : IsLocalMax g x ∨ IsLocalMin g x) :
    ∃ u' v', u' < x ∧ x < v' ∧
      Set.EqOn g (fun _ ↦ g x) (Set.Ioo u' v') := by
  have hx_mem : x ∈ Set.Ioo u v := ⟨hu, hv⟩
  have hEq_nhds : g =ᶠ[nhds x] fun y ↦ m * y + c := by
    -- The affine formula holds on an open interval, hence in a full neighborhood of `x`.
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    exact hEq hy
  have hderiv_affine : HasDerivAt (fun y : ℝ ↦ m * y + c) m x := by
    -- The local affine model has constant derivative `m`.
    simpa using ((hasDerivAt_id x).const_mul m).add_const c
  have hderiv_g : HasDerivAt g m x := hderiv_affine.congr_of_eventuallyEq hEq_nhds
  have hm_zero : m = 0 := by
    -- Fermat's theorem forces the affine slope to vanish at a local extremum.
    rcases hExt with hmax | hmin
    · simpa using hmax.hasDerivAt_eq_zero hderiv_g
    · simpa using hmin.hasDerivAt_eq_zero hderiv_g
  refine ⟨u, v, hu, hv, ?_⟩
  intro y hy
  -- Once the slope is zero, the affine model is constant on the whole interval.
  rw [hEq hy, hEq hx_mem, hm_zero]
  simp

/-- For a continuous 1-periodic function with a piecewise-affine witness on `[0, 1]`, if the
reflected sum is one at the intrinsic breakpoints, every extremum of the centered reflected sum
on that interval is zero. -/
private lemma nonzeroSymmetryExtremumAbsurd
    (hperiodic : Function.Periodic π 1) (hcontinuous : Continuous π)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm_checkpoints :
      ∀ ⦃r : ℝ⦄, PiecewiseLinearOnInterval.IsUnitBreakpoint π r → π r + π (-f - r) = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hExt :
      IsMaxOn (fun r ↦ π r + π (-f - r) - 1) (Set.Icc (0 : ℝ) 1) x ∨
        IsMinOn (fun r ↦ π r + π (-f - r) - 1) (Set.Icc (0 : ℝ) 1) x)
    (hneq : (π x + π (-f - x) - 1) ≠ 0) :
    False := by
  let defect : ℝ → ℝ := fun r ↦ π r + π (-f - r) - 1
  let levelSet : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {r : ℝ | defect r = defect x}
  have hExt' : IsMaxOn defect (Set.Icc (0 : ℝ) 1) x ∨ IsMinOn defect (Set.Icc (0 : ℝ) 1) x := by
    simpa [defect] using hExt
  have hx_nonzero : defect x ≠ 0 := by
    simpa [defect] using hneq
  have hcont_shift : Continuous fun r : ℝ ↦ -f - r := continuous_const.sub continuous_id
  have hcont_defect : Continuous defect := by
    -- The centered defect is continuous because it is built from `π` by translation and addition.
    dsimp [defect]
    exact (hcontinuous.add (hcontinuous.comp hcont_shift)).sub continuous_const
  have hlevel_nonempty : levelSet.Nonempty := by
    refine ⟨x, ?_⟩
    exact ⟨hx, rfl⟩
  have hcompact_level : IsCompact levelSet := by
    have hclosed_level : IsClosed {r : ℝ | defect r = defect x} := by
      exact isClosed_eq hcont_defect continuous_const
    simpa [levelSet] using (isCompact_Icc.inter_right hclosed_level)
  rcases hcompact_level.exists_isMinOn hlevel_nonempty continuous_id.continuousOn with
    ⟨x0, hx0_level, hx0_leftmost⟩
  have hx0_unit : x0 ∈ Set.Icc (0 : ℝ) 1 := hx0_level.1
  have hx0_value : defect x0 = defect x := hx0_level.2
  have hx0_nonzero : defect x0 ≠ 0 := by
    simpa [hx0_value] using hx_nonzero
  have hExt0 : IsMaxOn defect (Set.Icc (0 : ℝ) 1) x0 ∨ IsMinOn defect (Set.Icc (0 : ℝ) 1) x0 := by
    rcases hExt' with hmax | hmin
    · left
      rw [isMaxOn_iff] at hmax ⊢
      intro y hy
      calc
        defect y ≤ defect x := hmax y hy
        _ = defect x0 := hx0_value.symm
    · right
      rw [isMinOn_iff] at hmin ⊢
      intro y hy
      calc
        defect x0 = defect x := hx0_value
        _ ≤ defect y := hmin y hy
  have hx0_not_break : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π x0 := by
    intro hx0_break
    have hzero : defect x0 = 0 := by
      -- Intrinsic breakpoints satisfy the symmetry identity, so the defect vanishes there.
      have hsymm := h_symm_checkpoints hx0_break
      dsimp [defect] at *
      linarith
    exact hx0_nonzero hzero
  have hmate_not_break : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate f x0) := by
    intro hmate_break
    have hzero_mate : defect (symmetryMate f x0) = 0 := by
      -- The checkpoint hypothesis also makes the defect vanish when the mate is a breakpoint.
      have hsymm := h_symm_checkpoints hmate_break
      dsimp [defect] at *
      linarith
    have hmate_value : defect x0 = defect (symmetryMate f x0) := by
      -- Periodicity identifies the defect at `x0` with the defect at its mate.
      dsimp [defect]
      rw [periodic_eval_symmetryMate hperiodic f x0,
        periodic_eval_neg_add_symmetryMate hperiodic f x0]
      ring
    exact hx0_nonzero (hmate_value.trans hzero_mate)
  have hx0_inner : x0 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · refine lt_of_le_of_ne hx0_unit.1 ?_
      intro hx0_zero
      exact hx0_not_break (Or.inl hx0_zero.symm)
    · refine lt_of_le_of_ne hx0_unit.2 ?_
      intro hx0_one
      exact hx0_not_break (Or.inr <| Or.inl hx0_one)
  rcases symmetryDefect_hasAffineOpenInterval (π := π) hperiodic hpiece
      (f := f) hx0_inner hx0_not_break hmate_not_break with
    ⟨u, v, m, c, hu, hv, hEq_symm⟩
  have hEq_defect :
      Set.EqOn defect (fun y ↦ m * y + (c - 1)) (Set.Ioo u v) := by
    intro y hy
    -- Subtracting the constant `1` preserves the affine description of the defect.
    have hy_eq := hEq_symm hy
    dsimp [defect] at *
    linarith
  have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ nhds x0 := by
    -- An interior point of `[0, 1]` sees the whole closed interval as a neighborhood set.
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx0_inner) ?_
    intro y hy
    exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hLocal : IsLocalMax defect x0 ∨ IsLocalMin defect x0 := by
    rcases hExt0 with hmax | hmin
    · exact Or.inl (hmax.isLocalMax hIcc_nhds)
    · exact Or.inr (hmin.isLocalMin hIcc_nhds)
  rcases affinePlateauOfLocalExtremum hu hv hEq_defect hLocal with
    ⟨u', v', hu', hv', hPlateau⟩
  let y : ℝ := (max u' 0 + x0) / 2
  have hmax_lt_x0 : max u' 0 < x0 := by
    exact max_lt hu' hx0_inner.1
  have hy_lt_x0 : y < x0 := by
    -- Choose a plateau point strictly to the left of `x0` but still inside `[0, 1]`.
    dsimp [y]
    linarith
  have hy_Ioo : y ∈ Set.Ioo u' v' := by
    refine ⟨?_, ?_⟩
    · have hu'_le : u' ≤ max u' 0 := le_max_left _ _
      dsimp [y]
      linarith
    · exact lt_of_lt_of_le hy_lt_x0 (le_of_lt hv')
  have hy_unit : y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · have hzero_le : (0 : ℝ) ≤ max u' 0 := le_max_right _ _
      dsimp [y]
      linarith
    · exact le_of_lt (lt_of_lt_of_le hy_lt_x0 hx0_unit.2)
  have hy_level : y ∈ levelSet := by
    refine ⟨hy_unit, ?_⟩
    simpa [hx0_value] using hPlateau hy_Ioo
  have hx0_le_y : x0 ≤ y := by
    rw [isMinOn_iff] at hx0_leftmost
    exact hx0_leftmost y hy_level
  exact (not_le_of_gt hy_lt_x0) hx0_le_y

/-- For a continuous 1-periodic function with a piecewise-affine witness on `[0, 1]`, if the
reflected sum `π r + π (-f - r)` equals one at every intrinsic unit-interval breakpoint, it
equals one throughout `[0, 1]`. -/
private lemma symmetryEqOneOnUnitIntervalOfBreakpointCheck
    (hperiodic : Function.Periodic π 1) (hcontinuous : Continuous π)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm_checkpoints :
      ∀ ⦃r : ℝ⦄, PiecewiseLinearOnInterval.IsUnitBreakpoint π r → π r + π (-f - r) = 1) :
    Set.EqOn (fun r ↦ π r + π (-f - r)) (fun _ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
  let defect : ℝ → ℝ := fun r ↦ π r + π (-f - r) - 1
  have hcont_shift : Continuous fun r : ℝ ↦ -f - r := continuous_const.sub continuous_id
  have hcont_defect : Continuous defect := by
    -- The centered defect is continuous on `[0, 1]`, so it attains both extrema there.
    dsimp [defect]
    exact (hcontinuous.add (hcontinuous.comp hcont_shift)).sub continuous_const
  rcases isCompact_Icc.exists_isMaxOn
      (s := Set.Icc (0 : ℝ) 1) (f := defect) ⟨0, by simp⟩ hcont_defect.continuousOn with
    ⟨xMax, hxMax_mem, hxMax⟩
  rcases isCompact_Icc.exists_isMinOn
      (s := Set.Icc (0 : ℝ) 1) (f := defect) ⟨0, by simp⟩ hcont_defect.continuousOn with
    ⟨xMin, hxMin_mem, hxMin⟩
  have hxMax_zero : defect xMax = 0 := by
    by_contra hxMax_nonzero
    exact nonzeroSymmetryExtremumAbsurd
      (π := π) hperiodic hcontinuous hpiece h_symm_checkpoints
      hxMax_mem (Or.inl hxMax) hxMax_nonzero
  have hxMin_zero : defect xMin = 0 := by
    by_contra hxMin_nonzero
    exact nonzeroSymmetryExtremumAbsurd
      (π := π) hperiodic hcontinuous hpiece h_symm_checkpoints
      hxMin_mem (Or.inr hxMin) hxMin_nonzero
  intro r hr
  have hmax_bound : defect r ≤ defect xMax := by
    rw [isMaxOn_iff] at hxMax
    exact hxMax r hr
  have hmin_bound : defect xMin ≤ defect r := by
    rw [isMinOn_iff] at hxMin
    exact hxMin r hr
  -- The maximum and minimum of the defect are both zero, so the defect itself vanishes.
  have hdefect_zero : defect r = 0 := by
    linarith [hmax_bound, hmin_bound, hxMax_zero, hxMin_zero]
  dsimp [defect] at hdefect_zero
  linarith

/-- If a 1-periodic function fails subadditivity, the fractional parts of a violating pair
also violate subadditivity and belong to the unit square. -/
lemma exists_unitSquare_violation_of_not_subadditive
    (hperiodic : Function.Periodic π 1) (hnot : ¬ π.Subadditive) :
    ∃ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧ π (a + b) > π a + π b := by
  -- Normalize a violating pair to `[0,1]^2` using periodicity in each coordinate.
  have hnot' : ∃ a b : ℝ, π (a + b) > π a + π b := by
    simpa [Function.Subadditive, not_forall, not_le] using hnot
  rcases hnot' with ⟨a, b, hbad⟩
  refine ⟨Int.fract a, Int.fract b, ?_, ?_, ?_⟩
  · constructor
    · exact Int.fract_nonneg a
    · exact le_of_lt (Int.fract_lt_one a)
  · constructor
    · exact Int.fract_nonneg b
    · exact le_of_lt (Int.fract_lt_one b)
  have ha : π a = π (Int.fract a) := by
    calc
      π a = π (Int.fract a + (Int.floor a : ℝ)) := by rw [Int.fract_add_floor]
      _ = π (Int.fract a) := by
        simpa using (hperiodic.int_mul (Int.floor a) (Int.fract a))
  have hb : π b = π (Int.fract b) := by
    calc
      π b = π (Int.fract b + (Int.floor b : ℝ)) := by rw [Int.fract_add_floor]
      _ = π (Int.fract b) := by
        simpa using (hperiodic.int_mul (Int.floor b) (Int.fract b))
  have hab : π (a + b) = π (Int.fract a + Int.fract b) := by
    have hsum :
        a + b = Int.fract a + Int.fract b + ((Int.floor a + Int.floor b : ℤ) : ℝ) := by
      calc
        a + b =
            (Int.fract a + (Int.floor a : ℝ)) + (Int.fract b + (Int.floor b : ℝ)) := by
              rw [Int.fract_add_floor, Int.fract_add_floor]
        _ = Int.fract a + Int.fract b + ((Int.floor a + Int.floor b : ℤ) : ℝ) := by
              rw [Int.cast_add]
              ring_nf
    calc
      π (a + b) =
          π (Int.fract a + Int.fract b + ((Int.floor a + Int.floor b : ℤ) : ℝ)) := by
            rw [hsum]
      _ = π (Int.fract a + Int.fract b) := by
        simpa [add_assoc, add_left_comm, add_comm] using
          (hperiodic.int_mul (Int.floor a + Int.floor b) (Int.fract a + Int.fract b))
  linarith

/-- At a minimum of a reflected sum, each left affine slope is bounded by the opposite right
affine slope. -/
private lemma affineSideSlopeBoundsAtReflectedMinimum
    {g : ℝ → ℝ} {x z constant pLeft pRight qLeft qRight : ℝ}
    (hx : HasAffineSidesAt g x pLeft pRight)
    (hz : HasAffineSidesAt g z qLeft qRight)
    (hmin : ∀ y : ℝ,
      constant + g x + g z ≤ constant + g y + g (z + x - y)) :
    pLeft ≤ qRight ∧ qLeft ≤ pRight := by
  rcases hx with ⟨uX, vX, huX, hvX, hxLeft, hxRight⟩
  rcases hz with ⟨uZ, vZ, huZ, hvZ, hzLeft, hzRight⟩
  have hleft_bound : pLeft ≤ qRight := by
    let d : ℝ := min ((x - uX) / 2) ((vZ - z) / 2)
    have hd : 0 < d := by
      dsimp [d]
      exact lt_min (half_pos (sub_pos.mpr huX)) (half_pos (sub_pos.mpr hvZ))
    have hx_arg : x - d ∈ Set.Icc uX x := by
      constructor
      · dsimp [d]
        have hd_bound : d ≤ (x - uX) / 2 := min_le_left _ _
        linarith
      · linarith
    have hz_arg : z + d ∈ Set.Icc z vZ := by
      constructor
      · linarith
      · dsimp [d]
        have hd_bound : d ≤ (vZ - z) / 2 := min_le_right _ _
        linarith
    have hminimum := hmin (x - d)
    have hx_formula := hxLeft hx_arg
    have hz_formula := hzRight hz_arg
    have hreflect : z + x - (x - d) = z + d := by ring
    rw [hreflect, hx_formula, hz_formula] at hminimum
    nlinarith
  have hright_bound : qLeft ≤ pRight := by
    let d : ℝ := min ((vX - x) / 2) ((z - uZ) / 2)
    have hd : 0 < d := by
      dsimp [d]
      exact lt_min (half_pos (sub_pos.mpr hvX)) (half_pos (sub_pos.mpr huZ))
    have hx_arg : x + d ∈ Set.Icc x vX := by
      constructor
      · linarith
      · dsimp [d]
        have hd_bound : d ≤ (vX - x) / 2 := min_le_left _ _
        linarith
    have hz_arg : z - d ∈ Set.Icc uZ z := by
      constructor
      · dsimp [d]
        have hd_bound : d ≤ (z - uZ) / 2 := min_le_right _ _
        linarith
      · linarith
    have hminimum := hmin (x + d)
    have hx_formula := hxRight hx_arg
    have hz_formula := hzLeft hz_arg
    have hreflect : z + x - (x + d) = z - d := by ring
    rw [hreflect, hx_formula, hz_formula] at hminimum
    nlinarith
  exact ⟨hleft_bound, hright_bound⟩

/-- A fixed-first-coordinate defect slice of a continuous function that takes a negative value
on `[0, 1]` has a leftmost minimizer there with negative defect. -/
private lemma leftmostBadSecondSliceMinimizer
    (hcontinuous : Continuous π) {a b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hbad : subadditivityDefect π a b < 0) :
    ∃ y0 : ℝ,
      y0 ∈ Set.Icc (0 : ℝ) 1 ∧
        subadditivityDefect π a y0 < 0 ∧
        IsMinOn (fun y ↦ subadditivityDefect π a y) (Set.Icc (0 : ℝ) 1) y0 ∧
        (∀ y ∈ Set.Icc (0 : ℝ) 1,
          subadditivityDefect π a y = subadditivityDefect π a y0 → y0 ≤ y) := by
  let slice : ℝ → ℝ := fun y ↦ subadditivityDefect π a y
  have hcont_slice : Continuous slice := by
    -- The fixed-`a` slice inherits continuity from `π`.
    simpa [slice] using continuous_subadditivityDefect_secondSlice (π := π) hcontinuous a
  rcases isCompact_Icc.exists_isMinOn
      (s := Set.Icc (0 : ℝ) 1) (f := slice) ⟨b, hb⟩ hcont_slice.continuousOn with
    ⟨yMin, hyMin_mem, hyMin⟩
  let levelSet : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {y : ℝ | slice y = slice yMin}
  have hlevel_nonempty : levelSet.Nonempty := by
    refine ⟨yMin, ?_⟩
    exact ⟨hyMin_mem, rfl⟩
  have hcompact_level : IsCompact levelSet := by
    have hclosed_level : IsClosed {y : ℝ | slice y = slice yMin} := by
      exact isClosed_eq hcont_slice continuous_const
    simpa [levelSet] using (isCompact_Icc.inter_right hclosed_level)
  rcases hcompact_level.exists_isMinOn hlevel_nonempty continuous_id.continuousOn with
    ⟨y0, hy0_level, hy0_leftmost⟩
  have hbad0 : slice y0 < 0 := by
    rw [isMinOn_iff] at hyMin
    have hyMin_le_bad : slice yMin ≤ slice b := hyMin b hb
    have hy0_eq : slice y0 = slice yMin := hy0_level.2
    linarith
  have hmin0 : IsMinOn slice (Set.Icc (0 : ℝ) 1) y0 := by
    -- The leftmost point of the minimizing level set is still a global minimizer of the slice.
    rw [isMinOn_iff] at hyMin ⊢
    intro y hy
    calc
      slice y0 = slice yMin := hy0_level.2
      _ ≤ slice y := hyMin y hy
  have hleftmost0 :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, slice y = slice y0 → y0 ≤ y := by
    -- Minimizing the identity on the level set records the leftmost minimizing point.
    intro y hy hy_eq
    have hy_level : y ∈ levelSet := by
      refine ⟨hy, ?_⟩
      exact hy_eq.trans hy0_level.2
    rw [isMinOn_iff] at hy0_leftmost
    exact hy0_leftmost y hy_level
  exact ⟨y0, hy0_level.1, hbad0, hmin0, hleftmost0⟩

/-- A minimum on one period of a one-periodic function is a global minimum. -/
private lemma globalMinimumOfOnePeriodicUnitMinimum
    {g : ℝ → ℝ} (hperiodic : Function.Periodic g 1) {x : ℝ}
    (hmin : IsMinOn g (Set.Icc (0 : ℝ) 1) x) :
    ∀ y : ℝ, g x ≤ g y := by
  rw [isMinOn_iff] at hmin
  intro y
  have hfract_mem : Int.fract y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩
  have hy_period : g y = g (Int.fract y) := by
    calc
      g y = g (Int.fract y + (Int.floor y : ℝ)) := by rw [Int.fract_add_floor]
      _ = g (Int.fract y) := by
        simpa using hperiodic.int_mul (Int.floor y) (Int.fract y)
  calc
    g x ≤ g (Int.fract y) := hmin (Int.fract y) hfract_mem
    _ = g y := hy_period.symm

/-- The fixed-first-coordinate subadditivity defect inherits one-periodicity from `π`. -/
lemma subadditivityDefect_secondSlice_periodic
    (hperiodic : Function.Periodic π 1) (a : ℝ) :
    Function.Periodic (fun y ↦ subadditivityDefect π a y) 1 := by
  intro y
  have hsum : π (a + (y + 1)) = π (a + y) := by
    calc
      π (a + (y + 1)) = π ((a + y) + 1) := by ring
      _ = π (a + y) := hperiodic (a + y)
  change π a + π (y + 1) - π (a + (y + 1)) = π a + π y - π (a + y)
  rw [hperiodic y, hsum]

/-- Symmetry rewrites a defect slice as a constant plus a reflected sum of two values of `π`. -/
private lemma subadditivityDefect_eq_reflectedSum
    (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1) (a y : ℝ) :
    subadditivityDefect π a y = π a - 1 + π y + π (-f - a - y) := by
  have hsymm_eval : π (a + y) + π (-f - a - y) = 1 := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h_symm (a + y)
  rw [subadditivityDefect]
  linarith

/-- For a symmetric 1-periodic function with a piecewise-affine witness on `[0, 1]`, a leftmost
minimum of a defect slice on that interval lies at an intrinsic breakpoint or has one as its
transported mate. -/
private lemma breakpointOrMateAtLeftmostSecondSliceMinimum
    (hperiodic : Function.Periodic π 1)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1)
    {a y0 : ℝ} (hy0 : y0 ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun y ↦ subadditivityDefect π a y) (Set.Icc (0 : ℝ) 1) y0)
    (hleftmost : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      subadditivityDefect π a y = subadditivityDefect π a y0 → y0 ≤ y) :
    PiecewiseLinearOnInterval.IsUnitBreakpoint π y0 ∨
      PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate (f + a) y0) := by
  by_contra hneither
  have hy0_not_break : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π y0 :=
    fun hy0_break ↦ hneither (Or.inl hy0_break)
  have hmate_not_break : ¬ PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate (f + a) y0) :=
    fun hmate_break ↦ hneither (Or.inr hmate_break)
  have hy0_inner : y0 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne hy0.1 ?_
      intro hy0_zero
      exact hy0_not_break (Or.inl hy0_zero.symm)
    · refine lt_of_le_of_ne hy0.2 ?_
      intro hy0_one
      exact hy0_not_break (Or.inr <| Or.inl hy0_one)
  rcases subadditivityDefectOnSecondSlice_hasAffineOpenInterval
      (π := π) (f := f) hperiodic hpiece h_symm hy0_inner
      hy0_not_break hmate_not_break with
    ⟨u, v, m, c, hu, hv, hEq⟩
  have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ nhds y0 := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy0_inner) ?_
    intro y hy
    exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hlocal : IsLocalMin (fun y ↦ subadditivityDefect π a y) y0 :=
    hmin.isLocalMin hIcc_nhds
  rcases affinePlateauOfLocalExtremum hu hv hEq (Or.inr hlocal) with
    ⟨u', v', hu', hv', hplateau⟩
  let y : ℝ := (max u' 0 + y0) / 2
  have hmax_lt : max u' 0 < y0 := max_lt hu' hy0_inner.1
  have hy_lt : y < y0 := by
    dsimp [y]
    linarith
  have hy_interval : y ∈ Set.Ioo u' v' := by
    constructor
    · dsimp [y]
      linarith [le_max_left u' 0]
    · exact hy_lt.trans hv'
  have hy_unit : y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [y]
      linarith [le_max_right u' 0]
    · exact le_trans hy_lt.le hy0.2
  have hy_same : subadditivityDefect π a y = subadditivityDefect π a y0 :=
    hplateau hy_interval
  have hy0_le := hleftmost y hy_unit hy_same
  exact (not_le_of_gt hy_lt) hy0_le

/-- For a continuous, symmetric, 1-periodic function with a piecewise-affine witness on
`[0, 1]`, a defect slice with a negative value on the interval has negative defect at an
intrinsic breakpoint where the function is locally convex. -/
lemma exists_locallyConvex_breakpoint_on_negative_slice
    (hperiodic : Function.Periodic π 1) (hcontinuous : Continuous π)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1)
    {a b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hbad : subadditivityDefect π a b < 0) :
    ∃ b' : ℝ,
      PiecewiseLinearOnInterval.IsUnitBreakpoint π b' ∧
        LocallyConvexAt π b' ∧
        subadditivityDefect π a b' < 0 := by
  rcases leftmostBadSecondSliceMinimizer (π := π) hcontinuous hb hbad with
    ⟨y0, hy0, hbad0, hmin0, hleftmost0⟩
  -- Use the unreduced reflected point for slope comparisons and reduce it modulo one
  -- when selecting an intrinsic breakpoint from the orbit.
  have horbit :
      PiecewiseLinearOnInterval.IsUnitBreakpoint π y0 ∨
        PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate (f + a) y0) :=
    breakpointOrMateAtLeftmostSecondSliceMinimum
      hperiodic hpiece h_symm hy0 hmin0 hleftmost0
  rcases PiecewiseLinearOnInterval.hasAffineSidesAt_and_fract_of_periodic hperiodic hpiece y0 with
    ⟨pLeft, pRight, hy0_sides, _hy0_fract_sides⟩
  let z : ℝ := -f - a - y0
  rcases PiecewiseLinearOnInterval.hasAffineSidesAt_and_fract_of_periodic hperiodic hpiece z with
    ⟨qLeft, qRight, hz_sides, hz_fract_sides⟩
  have hmate_fract : symmetryMate (f + a) y0 = Int.fract z := by
    dsimp [symmetryMate, z]
    congr 1
    ring
  have hmate_sides :
      HasAffineSidesAt π (symmetryMate (f + a) y0) qLeft qRight := by
    rw [hmate_fract]
    exact hz_fract_sides
  have hmate_unit : symmetryMate (f + a) y0 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [hmate_fract]
    exact ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  have hslice_periodic :
      Function.Periodic (fun y ↦ subadditivityDefect π a y) 1 :=
    subadditivityDefect_secondSlice_periodic hperiodic a
  have hglobal_min : ∀ y : ℝ,
      subadditivityDefect π a y0 ≤ subadditivityDefect π a y :=
    globalMinimumOfOnePeriodicUnitMinimum hslice_periodic hmin0
  have hreflected_min : ∀ y : ℝ,
      π a - 1 + π y0 + π z ≤ π a - 1 + π y + π (z + y0 - y) := by
    intro y
    have hleft :
        π a - 1 + π y0 + π z = subadditivityDefect π a y0 := by
      symm
      simpa [z] using subadditivityDefect_eq_reflectedSum (π := π) h_symm a y0
    have hright :
        subadditivityDefect π a y = π a - 1 + π y + π (z + y0 - y) := by
      calc
        subadditivityDefect π a y = π a - 1 + π y + π (-f - a - y) :=
          subadditivityDefect_eq_reflectedSum h_symm a y
        _ = π a - 1 + π y + π (z + y0 - y) := by
          congr 2
          dsimp [z]
          ring
    calc
      π a - 1 + π y0 + π z = subadditivityDefect π a y0 := hleft
      _ ≤ subadditivityDefect π a y := hglobal_min y
      _ = π a - 1 + π y + π (z + y0 - y) := hright
  have hslope_bounds : pLeft ≤ qRight ∧ qLeft ≤ pRight :=
    affineSideSlopeBoundsAtReflectedMinimum hy0_sides hz_sides hreflected_min
  have hbad_mate : subadditivityDefect π a (symmetryMate (f + a) y0) < 0 := by
    have htransport := (subadditivityDefect_transport hperiodic h_symm a y0).1
    exact htransport ▸ hbad0
  by_cases hp_order : pLeft ≤ pRight
  · by_cases hy0_break : PiecewiseLinearOnInterval.IsUnitBreakpoint π y0
    · -- At an intrinsic breakpoint, the ordered slopes supply local convexity.
      exact ⟨y0, hy0_break,
        HasAffineSidesAt.locallyConvexAt hy0_sides hp_order, hbad0⟩
    · have hmate_break : PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate (f + a) y0) :=
        horbit.resolve_left hy0_break
      have hy0_inner : y0 ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor
        · refine lt_of_le_of_ne hy0.1 ?_
          intro hy0_zero
          exact hy0_break (Or.inl hy0_zero.symm)
        · refine lt_of_le_of_ne hy0.2 ?_
          intro hy0_one
          exact hy0_break (Or.inr <| Or.inl hy0_one)
      rcases PiecewiseLinearOnInterval.hasAffineOpenInterval_of_not_isUnitBreakpoint (π := π) hpiece
          hy0_inner hy0_break with
        ⟨u, v, m, c, hu, hv, hEq⟩
      have hp_equal : pLeft = pRight :=
        HasAffineSidesAt.slopes_eq_of_eqOn_openInterval hy0_sides hu hv hEq
      have hq_order : qLeft ≤ qRight := by
        linarith [hslope_bounds.1, hslope_bounds.2]
      exact ⟨symmetryMate (f + a) y0, hmate_break,
        HasAffineSidesAt.locallyConvexAt hmate_sides hq_order, hbad_mate⟩
  · have hp_reverse : pRight < pLeft := lt_of_not_ge hp_order
    have hq_strict : qLeft < qRight := by
      exact lt_of_le_of_lt hslope_bounds.2 (lt_of_lt_of_le hp_reverse hslope_bounds.1)
    have hmate_break : PiecewiseLinearOnInterval.IsUnitBreakpoint π (symmetryMate (f + a) y0) :=
      PiecewiseLinearOnInterval.isUnitBreakpoint_of_ne_slopes
        hpiece hmate_unit hmate_sides (ne_of_lt hq_strict)
    -- A concave corner at the minimizer forces a strict convex corner at the reflected mate.
    exact ⟨symmetryMate (f + a) y0, hmate_break,
      HasAffineSidesAt.locallyConvexAt hmate_sides hq_strict.le, hbad_mate⟩

/-- A continuous, symmetric, 1-periodic function with a piecewise-affine witness on `[0, 1]`
that fails subadditivity has a violating pair of intrinsic breakpoints where it is locally
convex at both coordinates. -/
lemma exists_locallyConvex_breakpoint_violation
    (hperiodic : Function.Periodic π 1) (hcontinuous : Continuous π)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1)
    (hnot : ¬ π.Subadditive) :
    ∃ a b : ℝ,
      PiecewiseLinearOnInterval.IsUnitBreakpoint π a ∧
        PiecewiseLinearOnInterval.IsUnitBreakpoint π b ∧
        LocallyConvexAt π a ∧ LocallyConvexAt π b ∧
        π (a + b) > π a + π b := by
  rcases exists_unitSquare_violation_of_not_subadditive (π := π) hperiodic hnot with
    ⟨a0, b0, ha0, hb0, hbad0_raw⟩
  have hbad0 : subadditivityDefect π a0 b0 < 0 := by
    -- Rewrite the violating inequality into the defect sign convention used in this file.
    dsimp [subadditivityDefect] at *
    linarith
  rcases exists_locallyConvex_breakpoint_on_negative_slice
      (π := π) (f := f) hperiodic hcontinuous hpiece h_symm hb0 hbad0 with
    ⟨b1, hb1_break, hb1_convex, hbad1⟩
  have hbad1_swapped : subadditivityDefect π b1 a0 < 0 := by
    -- Swap the two coordinates and reuse symmetry of the scalar defect.
    simpa [subadditivityDefect_comm (π := π) a0 b1] using hbad1
  rcases exists_locallyConvex_breakpoint_on_negative_slice
      (π := π) (f := f) hperiodic hcontinuous hpiece h_symm ha0 hbad1_swapped with
    ⟨a1, ha1_break, ha1_convex, hbad2⟩
  refine ⟨a1, b1, ha1_break, hb1_break, ha1_convex, hb1_convex, ?_⟩
  -- Swap back to the user-facing order and unfold the defect inequality.
  have hbad2' : π (b1 + a1) > π b1 + π a1 := by
    dsimp [subadditivityDefect] at hbad2
    linarith
  simpa [add_comm, add_left_comm, add_assoc] using hbad2'

/-- For a continuous nonnegative 1-periodic function `π` with `π 0 = 0` and a piecewise-affine
witness on `[0, 1]`, verifying the symmetry equation at the intrinsic breakpoints suffices to
establish it everywhere. -/
theorem symmetry_of_breakpoint_checks
    (hperiodic : Function.Periodic π 1) (hcontinuous : Continuous π)
    (hnonneg : ∀ r : ℝ, 0 ≤ π r) (hzero : π 0 = 0)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm_breakpoints :
      ∀ ⦃r : ℝ⦄, PiecewiseLinearOnInterval.IsUnitBreakpoint π r → π r + π (-f - r) = 1) :
    ∀ r : ℝ, π r + π (-f - r) = 1 := by
  -- Periodicity extends the equality from the unit interval to every real point.
  let defect : ℝ → ℝ := fun r ↦ π r + π (-f - r)
  have hdefect_periodic : Function.Periodic defect 1 := by
    intro r
    dsimp [defect]
    rw [hperiodic r]
    have hshift : π (-f - (r + 1)) = π (-f - r) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (hperiodic (-f - r - 1)).symm
    rw [hshift]
  have hunit :
      Set.EqOn defect (fun _ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    symmetryEqOneOnUnitIntervalOfBreakpointCheck
      hperiodic hcontinuous hpiece h_symm_breakpoints
  have hglobal :
      defect = fun _ ↦ (1 : ℝ) :=
    eq_of_eqOn_unitInterval_of_onePeriodic hdefect_periodic
      (by intro r; rfl) hunit
  intro r
  have heq : π r + π (-f - r) = 1 := by
    simpa [defect] using congrFun hglobal r
  have hrelaxed : π r + π (-f - r) ≤ 1 + π 0 := by
    calc
      π r + π (-f - r) = 1 := heq
      _ ≤ 1 + π 0 := le_add_of_nonneg_right (hnonneg 0)
  have hupper : π r + π (-f - r) ≤ 1 := by
    calc
      π r + π (-f - r) ≤ 1 + π 0 := hrelaxed
      _ = 1 := by rw [hzero, add_zero]
  exact le_antisymm hupper heq.ge

/-- For a continuous nonnegative 1-periodic function `π` with `π 0 = 0`, a piecewise-affine
witness on `[0, 1]`, and symmetry `π r + π (-f - r) = 1`, subadditivity follows from the
inequality at intrinsic breakpoint pairs where `π` is locally convex at both coordinates. -/
theorem subadditive_of_locallyConvex_breakpoint_checks
    (hperiodic : Function.Periodic π 1) (hcontinuous : Continuous π)
    (hnonneg : ∀ r : ℝ, 0 ≤ π r) (hzero : π 0 = 0)
    (hpiece : PiecewiseLinearOnInterval 0 1 π)
    (h_symm : ∀ r : ℝ, π r + π (-f - r) = 1)
    (h_subadd_breakpoints :
      ∀ ⦃a b : ℝ⦄, PiecewiseLinearOnInterval.IsUnitBreakpoint π a →
        PiecewiseLinearOnInterval.IsUnitBreakpoint π b →
        LocallyConvexAt π a → LocallyConvexAt π b → π (a + b) ≤ π a + π b) :
    π.Subadditive := by
  classical
  -- A negative defect at a locally convex breakpoint pair contradicts the checked inequalities.
  by_contra hnot
  rcases exists_locallyConvex_breakpoint_violation
      hperiodic hcontinuous hpiece h_symm hnot with
    ⟨a, b, ha_break, hb_break, ha_convex, hb_convex, hbad⟩
  have hchecked : π (a + b) ≤ π a + π b :=
    h_subadd_breakpoints ha_break hb_break ha_convex hb_convex
  have hrelaxed : π (a + b) ≤ π a + π b + π 0 := by
    exact hchecked.trans (le_add_of_nonneg_right (hnonneg 0))
  have hchecked' : π (a + b) ≤ π a + π b := by
    calc
      π (a + b) ≤ π a + π b + π 0 := hrelaxed
      _ = π a + π b := by rw [hzero, add_zero]
  linarith

end ReasLib.Optimization.IntegerProgramming.GomoryGroup
