/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SheraliAdams
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Conditioning in the Sherali–Adams hierarchy

Subset moments are conditioned on a variable being one by inserting its
index and dividing by the singleton moment. Conditioning on zero instead
takes the difference of the original and inserted moments and divides by
one minus the singleton moment.

If the corresponding denominator is positive and the original moments
satisfy the inequalities obtained by multiplying the presented lower-level
inequalities by `x_h` or `1 - x_h`, the conditioned moments satisfy that
lower-level relaxation.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.4.2.
-/

public section

open scoped SheraliAdamsNotation

namespace SheraliAdams.Conditioning

variable {n t : ℕ}

/-- A real-valued family indexed by subsets, used for the coefficients of a linearized
Sherali–Adams inequality or for subset moments. -/
abbrev CoeffFamily (n : ℕ) := Finset (Fin n) → ℝ

/-- A presentation of `R_{t}(P)` by coefficient families whose nonnegative linear forms cut
out the relaxation. -/
structure StepInequalityPresentation
    (P : Set (Fin n → ℝ))
    (t : ℕ) where
  inequalities : Set (CoeffFamily n)
  mem_relaxation_iff' :
    ∀ y : CoeffFamily n, y ∈ R_{t}(P) ↔ ∀ c ∈ inequalities, 0 ≤ dotProduct c y

namespace StepInequalityPresentation

variable {P : Set (Fin n → ℝ)} {t : ℕ}

/-- A moment vector satisfies a presentation when it satisfies every inequality in the
presenting family. -/
@[expose] def Satisfies
    (presentation : StepInequalityPresentation P t)
    (y : CoeffFamily n) : Prop :=
  ∀ c ∈ presentation.inequalities, 0 ≤ dotProduct c y

/-- Satisfaction of a presentation is equivalent to nonnegativity of the dot product
with each coefficient family. -/
@[simp] theorem satisfies_iff
    (presentation : StepInequalityPresentation P t)
    (y : CoeffFamily n) :
    presentation.Satisfies y ↔
      ∀ c ∈ presentation.inequalities, 0 ≤ dotProduct c y :=
  Iff.rfl

/-- A presentation exposes membership in `R_{t}(P)` as satisfaction of its inequalities. -/
@[simp] theorem mem_relaxation_iff
    (presentation : StepInequalityPresentation P t)
    (y : CoeffFamily n) :
    y ∈ R_{t}(P) ↔ presentation.Satisfies y :=
  presentation.mem_relaxation_iff' y

end StepInequalityPresentation

/-- The conditioned vector `onOne widehat_y h` obtained from `widehat_y` by fixing the variable
`x_h = 1`. Its coordinates are
`onOne widehat_y h S = widehat_y ({h} : Finset (Fin n))⁻¹ * widehat_y (insert h S)`. -/
@[expose] noncomputable def onOne
    (widehat_y : CoeffFamily n) (h : Fin n) : CoeffFamily n :=
  fun S ↦ (widehat_y ({h} : Finset (Fin n)))⁻¹ * widehat_y (insert h S)

/-- `onOne widehat_y h` is given coordinatewise by the conditioning rule for `x_h = 1`. -/
@[simp] theorem onOne_apply
    (widehat_y : CoeffFamily n) (h : Fin n) (S : Finset (Fin n)) :
    onOne widehat_y h S =
      (widehat_y ({h} : Finset (Fin n)))⁻¹ * widehat_y (insert h S) :=
  rfl

/-- The conditioned vector `onZero widehat_y h` obtained from `widehat_y` by fixing the variable
`x_h = 0`. Its coordinates are
`onZero widehat_y h S =
  (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ * (widehat_y S - widehat_y (insert h S))`. -/
@[expose] noncomputable def onZero
    (widehat_y : CoeffFamily n) (h : Fin n) : CoeffFamily n :=
  fun S ↦
    (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ *
      (widehat_y S - widehat_y (insert h S))

/-- `onZero widehat_y h` is given coordinatewise by the conditioning rule for `x_h = 0`. -/
@[simp] theorem onZero_apply
    (widehat_y : CoeffFamily n) (h : Fin n) (S : Finset (Fin n)) :
    onZero widehat_y h S =
      (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ *
        (widehat_y S - widehat_y (insert h S)) :=
  rfl

/-- The coefficient family obtained by multiplying a squarefree linearized inequality by `x_h`
and using `x_h² = x_h`. -/
@[expose] def liftOnOne
    (c : CoeffFamily n)
    (h : Fin n) : CoeffFamily n :=
  fun S ↦ if h ∈ S then c S + c (S.erase h) else 0

/-- `liftOnOne c h` is given by the coefficient rule induced by multiplying by `x_h`. -/
@[simp] theorem liftOnOne_apply
    (c : CoeffFamily n)
    (h : Fin n)
    (S : Finset (Fin n)) :
    liftOnOne c h S =
      if h ∈ S then c S + c (S.erase h) else 0 :=
  rfl

/-- The coefficient family obtained by multiplying a squarefree linearized inequality by `1 - x_h`
and using `x_h² = x_h`. -/
@[expose] def liftOnZero
    (c : CoeffFamily n)
    (h : Fin n) : CoeffFamily n :=
  fun S ↦ if h ∈ S then -c (S.erase h) else c S

/-- `liftOnZero c h` is given by the coefficient rule for the lift by `1 - x_h`. -/
@[simp] theorem liftOnZero_apply
    (c : CoeffFamily n)
    (h : Fin n)
    (S : Finset (Fin n)) :
    liftOnZero c h S =
      if h ∈ S then -c (S.erase h) else c S :=
  rfl

/-- The dot product splits into terms over subsets omitting `h` and terms over subsets obtained
by inserting `h` into a subset of `Finset.univ.erase h`. -/
theorem dotProduct_splitAtSingleton
    (c y : CoeffFamily n)
    (h : Fin n) :
    dotProduct c y =
      Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset) (fun S ↦ c S * y S)
        + Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
            (fun S ↦ c (insert h S) * y (insert h S)) := by
  -- Split the powerset of `Finset.univ` using the distinguished singleton `{h}`.
  rw [dotProduct, ← Finset.powerset_univ]
  rw [← Finset.insert_erase (s := (Finset.univ : Finset (Fin n))) (a := h) (by simp)]
  simpa using
    (Finset.sum_powerset_insert
      (s := ((Finset.univ : Finset (Fin n)).erase h))
      (a := h)
      (ha := by simp)
      (f := fun S ↦ c S * y S))

/-- If `h ∉ S`, the `onZero` coordinate indexed by `insert h S` vanishes. -/
theorem onZero_apply_insert
    (widehat_y : CoeffFamily n)
    (h : Fin n)
    (S : Finset (Fin n))
    (hhS : h ∉ S) :
    onZero widehat_y h (insert h S) = 0 := by
  -- The numerator cancels because inserting `h` twice does not change the set.
  simp [onZero_apply, hhS]

/-- Evaluating an inequality on `onOne widehat_y h` is the inverse singleton
coordinate times the lifted inequality evaluated on `widehat_y`. -/
theorem dotProduct_onOne
    (c widehat_y : CoeffFamily n)
    (h : Fin n) :
    dotProduct c (onOne widehat_y h) =
      (widehat_y ({h} : Finset (Fin n)))⁻¹ *
        dotProduct (liftOnOne c h) widehat_y := by
  have hLift :
      dotProduct (liftOnOne c h) widehat_y =
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦ (liftOnOne c h) (insert h S) * widehat_y (insert h S)) := by
    -- The lift by `x_h` contributes only on subsets that already contain `h`.
    rw [dotProduct_splitAtSingleton (c := liftOnOne c h) (y := widehat_y) (h := h)]
    have hZero :
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦ liftOnOne c h S * widehat_y S) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro S hS
      have hhS : h ∉ S :=
        Finset.notMem_of_mem_powerset_of_notMem hS (by simp)
      simp [liftOnOne_apply, hhS]
    rw [hZero, zero_add]
  have hSummand :
      ∀ S ∈ (((Finset.univ : Finset (Fin n)).erase h).powerset),
        c S * onOne widehat_y h S + c (insert h S) * onOne widehat_y h (insert h S) =
          (widehat_y ({h} : Finset (Fin n)))⁻¹ *
            ((liftOnOne c h) (insert h S) * widehat_y (insert h S)) := by
    intro S hS
    have hhS : h ∉ S :=
      Finset.notMem_of_mem_powerset_of_notMem hS (by simp)
    simp [onOne_apply, liftOnOne_apply, hhS, mul_add, add_mul, mul_assoc, mul_comm, add_comm]
  -- Rewrite both halves of the split sum using the conditioning formula for `onOne`.
  calc
    dotProduct c (onOne widehat_y h)
      =
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦
            c S * onOne widehat_y h S + c (insert h S) * onOne widehat_y h (insert h S)) := by
            rw [dotProduct_splitAtSingleton (c := c) (y := onOne widehat_y h) (h := h)]
            rw [← Finset.sum_add_distrib]
    _ =
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦
            (widehat_y ({h} : Finset (Fin n)))⁻¹ *
              ((liftOnOne c h) (insert h S) * widehat_y (insert h S))) := by
            refine Finset.sum_congr rfl ?_
            intro S hS
            exact hSummand S hS
    _ =
        (widehat_y ({h} : Finset (Fin n)))⁻¹ *
          Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
            (fun S ↦ (liftOnOne c h) (insert h S) * widehat_y (insert h S)) := by
            rw [Finset.mul_sum]
    _ = (widehat_y ({h} : Finset (Fin n)))⁻¹ * dotProduct (liftOnOne c h) widehat_y := by
          rw [hLift]

/-- Evaluating an inequality on `onZero widehat_y h` is the inverse
denominator `1 - widehat_y {h}` times the lifted inequality evaluated on `widehat_y`. -/
theorem dotProduct_onZero
    (c widehat_y : CoeffFamily n)
    (h : Fin n) :
    dotProduct c (onZero widehat_y h) =
      (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ *
        dotProduct (liftOnZero c h) widehat_y := by
  have hLift :
      dotProduct (liftOnZero c h) widehat_y =
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦ c S * widehat_y S + (-c S) * widehat_y (insert h S)) := by
    -- The split lift by `1 - x_h` gives the original term on `S` and `-c S` on `insert h S`.
    calc
      dotProduct (liftOnZero c h) widehat_y
        =
          Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
            (fun S ↦ (liftOnZero c h) S * widehat_y S)
            + Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
                (fun S ↦ (liftOnZero c h) (insert h S) * widehat_y (insert h S)) := by
              rw [dotProduct_splitAtSingleton (c := liftOnZero c h) (y := widehat_y) (h := h)]
      _ =
          Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
            (fun S ↦ c S * widehat_y S)
            + Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
                (fun S ↦ (-c S) * widehat_y (insert h S)) := by
              congr 1
              · refine Finset.sum_congr rfl ?_
                intro S hS
                have hhS : h ∉ S :=
                  Finset.notMem_of_mem_powerset_of_notMem hS (by simp)
                simp [liftOnZero_apply, hhS]
              · refine Finset.sum_congr rfl ?_
                intro S hS
                have hhS : h ∉ S :=
                  Finset.notMem_of_mem_powerset_of_notMem hS (by simp)
                simp [liftOnZero_apply, hhS]
      _ =
          Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
            (fun S ↦ c S * widehat_y S + (-c S) * widehat_y (insert h S)) := by
              rw [← Finset.sum_add_distrib]
  have hZero :
      Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
        (fun S ↦ c (insert h S) * onZero widehat_y h (insert h S)) = 0 := by
    -- The `h`-containing half vanishes for `onZero`.
    refine Finset.sum_eq_zero ?_
    intro S hS
    have hhS : h ∉ S :=
      Finset.notMem_of_mem_powerset_of_notMem hS (by simp)
    rw [onZero_apply_insert widehat_y h S hhS]
    simp
  have hSummand :
      ∀ S ∈ (((Finset.univ : Finset (Fin n)).erase h).powerset),
        c S * onZero widehat_y h S =
          (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ *
            (c S * widehat_y S + (-c S) * widehat_y (insert h S)) := by
    intro S hS
    have hhS : h ∉ S :=
      Finset.notMem_of_mem_powerset_of_notMem hS (by simp)
    simp [onZero_apply, sub_eq_add_neg, mul_add, add_mul, mul_assoc, mul_comm]
  calc
    dotProduct c (onZero widehat_y h)
      =
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦ c S * onZero widehat_y h S) := by
            rw [dotProduct_splitAtSingleton (c := c) (y := onZero widehat_y h) (h := h)]
            rw [hZero, add_zero]
    _ =
        Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
          (fun S ↦
            (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ *
              (c S * widehat_y S + (-c S) * widehat_y (insert h S))) := by
            refine Finset.sum_congr rfl ?_
            intro S hS
            exact hSummand S hS
    _ =
        (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ *
          Finset.sum (((Finset.univ : Finset (Fin n)).erase h).powerset)
            (fun S ↦ c S * widehat_y S + (-c S) * widehat_y (insert h S)) := by
            rw [Finset.mul_sum]
    _ = (1 - widehat_y ({h} : Finset (Fin n)))⁻¹ * dotProduct (liftOnZero c h) widehat_y := by
          rw [hLift]

/-- If `widehat_y` satisfies every presented inequality lifted by `x_h`
and the conditioning denominator `widehat_y {h}` is nonnegative and
nonzero, then the conditioned vector `onOne widehat_y h` satisfies the original presentation. -/
theorem onOne_satisfies
    {P : Set (Fin n → ℝ)} {t : ℕ}
    (presentation : StepInequalityPresentation P t)
    (widehat_y : CoeffFamily n)
    (h : Fin n)
    (hh_nonneg : 0 ≤ widehat_y ({h} : Finset (Fin n)))
    (hh_nonzero : widehat_y ({h} : Finset (Fin n)) ≠ 0)
    (hpositive :
      ∀ c ∈ presentation.inequalities, 0 ≤ dotProduct (liftOnOne c h) widehat_y) :
    presentation.Satisfies (onOne widehat_y h) := by
  have _ : widehat_y ({h} : Finset (Fin n)) ≠ 0 := hh_nonzero
  -- Rewrite the conditioned evaluation as a nonnegative scalar multiple of the lifted inequality.
  intro c hc
  rw [dotProduct_onOne]
  exact mul_nonneg (inv_nonneg.mpr hh_nonneg) (hpositive c hc)

/-- If `widehat_y` satisfies every presented inequality lifted by `1 - x_h`
and the conditioning denominator `1 - widehat_y {h}` is
nonnegative and nonzero, then the conditioned vector `onZero widehat_y h` satisfies the original
presentation. -/
theorem onZero_satisfies
    {P : Set (Fin n → ℝ)} {t : ℕ}
    (presentation : StepInequalityPresentation P t)
    (widehat_y : CoeffFamily n)
    (h : Fin n)
    (hh_le_one : widehat_y ({h} : Finset (Fin n)) ≤ 1)
    (hh_ne_one : widehat_y ({h} : Finset (Fin n)) ≠ 1)
    (hnegative :
      ∀ c ∈ presentation.inequalities, 0 ≤ dotProduct (liftOnZero c h) widehat_y) :
    presentation.Satisfies (onZero widehat_y h) := by
  have _ : widehat_y ({h} : Finset (Fin n)) ≠ 1 := hh_ne_one
  have hDenomNonneg : 0 ≤ 1 - widehat_y ({h} : Finset (Fin n)) :=
    sub_nonneg.mpr hh_le_one
  -- Rewrite the conditioned evaluation as a nonnegative scalar multiple of the lifted inequality.
  intro c hc
  rw [dotProduct_onZero]
  exact mul_nonneg (inv_nonneg.mpr hDenomNonneg) (hnegative c hc)

/-- A nonzero singleton coordinate of a point in `R_{t}(P)` is positive. -/
theorem singleton_pos_of_ne_zero
    {P : Set (Fin n → ℝ)} {t : ℕ}
    {widehat_y : CoeffFamily n}
    (hy : widehat_y ∈ R_{t}(P))
    (h : Fin n)
    (hh_nonzero : widehat_y ({h} : Finset (Fin n)) ≠ 0) :
    0 < widehat_y ({h} : Finset (Fin n)) := by
  exact lt_of_le_of_ne
    (SheraliAdams.coordinate_nonneg hy (by simp))
    hh_nonzero.symm

/-- A singleton coordinate of a point in `R_{t}(P)` that is not equal to `1` is strictly less
than `1`, so the denominator in `onZero` is positive. -/
theorem singleton_lt_one_of_ne_one
    {P : Set (Fin n → ℝ)} {t : ℕ}
    {widehat_y : CoeffFamily n}
    (hy : widehat_y ∈ R_{t}(P))
    (h : Fin n)
    (hh_ne_one : widehat_y ({h} : Finset (Fin n)) ≠ 1) :
    widehat_y ({h} : Finset (Fin n)) < 1 := by
  exact lt_of_le_of_ne
    (SheraliAdams.coordinate_le_one hy (by simp))
    hh_ne_one

/-- If `widehat_y ∈ R_{t}(P)` and `widehat_y {h} ≠ 1`, then the denominator in the conditioning
rule for `onZero widehat_y h` is positive. -/
theorem one_sub_singleton_pos_of_ne_one
    {P : Set (Fin n → ℝ)} {t : ℕ}
    {widehat_y : CoeffFamily n}
    (hy : widehat_y ∈ R_{t}(P))
    (h : Fin n)
    (hh_ne_one : widehat_y ({h} : Finset (Fin n)) ≠ 1) :
    0 < 1 - widehat_y ({h} : Finset (Fin n)) := by
  exact sub_pos.mpr
    (singleton_lt_one_of_ne_one hy h hh_ne_one)

/-- If every inequality in a presentation acquires, by multiplying
with `x_h`, a lifted inequality satisfied by `widehat_y`, and `widehat_y {h}` is nonnegative and
nonzero, then the conditioned vector `onOne widehat_y h` belongs to `R_{t - 1}(P)`. -/
theorem onOne_mem_relaxation
    (P : Set (Fin n → ℝ))
    (presentation : StepInequalityPresentation P (t - 1))
    (widehat_y : CoeffFamily n)
    (h : Fin n)
    (hh_nonneg : 0 ≤ widehat_y ({h} : Finset (Fin n)))
    (hh_nonzero : widehat_y ({h} : Finset (Fin n)) ≠ 0)
    (hpositive :
      ∀ c ∈ presentation.inequalities,
        0 ≤ dotProduct (liftOnOne c h) widehat_y) :
    onOne widehat_y h ∈ R_{t - 1}(P) := by
  exact (presentation.mem_relaxation_iff (onOne widehat_y h)).2
    (onOne_satisfies presentation widehat_y h hh_nonneg hh_nonzero hpositive)

/-- If every inequality in a presentation acquires, by multiplying
with `1 - x_h`, a lifted inequality satisfied by `widehat_y`, and `widehat_y {h} ≤ 1` with
`widehat_y {h} ≠ 1`, then the conditioned vector `onZero widehat_y h` belongs to
`R_{t - 1}(P)`. -/
theorem onZero_mem_relaxation
    (P : Set (Fin n → ℝ))
    (presentation : StepInequalityPresentation P (t - 1))
    (widehat_y : CoeffFamily n)
    (h : Fin n)
    (hh_le_one : widehat_y ({h} : Finset (Fin n)) ≤ 1)
    (hh_ne_one : widehat_y ({h} : Finset (Fin n)) ≠ 1)
    (hnegative :
      ∀ c ∈ presentation.inequalities,
        0 ≤ dotProduct (liftOnZero c h) widehat_y) :
    onZero widehat_y h ∈ R_{t - 1}(P) := by
  exact (presentation.mem_relaxation_iff (onZero widehat_y h)).2
    (onZero_satisfies presentation widehat_y h hh_le_one hh_ne_one hnegative)

/-- If the singleton coordinate at `h` lies between zero and one and differs from both
endpoints, and `widehat_y` satisfies each presented inequality lifted by `x_h` and by
`1 - x_h`, both conditioned vectors belong to `R_{t - 1}(P)`. -/
theorem onOne_and_onZero_mem_relaxation
    (P : Set (Fin n → ℝ))
    (presentation : StepInequalityPresentation P (t - 1))
    (widehat_y : CoeffFamily n)
    (h : Fin n)
    (hh_nonneg : 0 ≤ widehat_y ({h} : Finset (Fin n)))
    (hh_nonzero : widehat_y ({h} : Finset (Fin n)) ≠ 0)
    (hpositive :
      ∀ c ∈ presentation.inequalities,
        0 ≤ dotProduct (liftOnOne c h) widehat_y)
    (hh_le_one : widehat_y ({h} : Finset (Fin n)) ≤ 1)
    (hh_ne_one : widehat_y ({h} : Finset (Fin n)) ≠ 1)
    (hnegative :
      ∀ c ∈ presentation.inequalities,
        0 ≤ dotProduct (liftOnZero c h) widehat_y) :
    onOne widehat_y h ∈ R_{t - 1}(P) ∧
      onZero widehat_y h ∈ R_{t - 1}(P) := by
  constructor
  · exact
      onOne_mem_relaxation
        P presentation widehat_y h hh_nonneg hh_nonzero hpositive
  · exact
      onZero_mem_relaxation
        P presentation widehat_y h hh_le_one hh_ne_one hnegative

end SheraliAdams.Conditioning
