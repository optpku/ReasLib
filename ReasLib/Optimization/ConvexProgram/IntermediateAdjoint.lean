/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.Intermediate
public import ReasLib.Analysis.Convex.ProperFunction
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.InfimalConvolution.Indicator
import ReasLib.Data.EReal.Infimum
import ReasLib.Data.EReal.Infimum.Separable
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adjoint bounds and coordinate reductions for intermediate convex programs -/

public section

open scoped BigOperators Matrix Pointwise

namespace IntermediateProgram

/-- Properness provides a value below positive infinity for the head function
and for every constraint function. -/
private lemma exists_finiteWitnessFamily
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i)) :
    ∃ y0 : Fin n0 → ℝ, data.h0 y0 ≠ (⊤ : EReal) ∧
      ∃ y : ∀ i : Fin m, Fin (ni i) → ℝ, ∀ i : Fin m, data.h i (y i) ≠ (⊤ : EReal) := by
  classical
  -- Properness provides a point where `h₀` is finite above.
  rcases hh0.effective_domain_nonempty with ⟨y0, hy0⟩
  -- The same properness argument applies independently to each indexed function `hᵢ`.
  have hy_exists : ∀ i : Fin m, ∃ yi : Fin (ni i) → ℝ, data.h i yi ≠ (⊤ : EReal) := by
    intro i
    obtain ⟨yi, hyi⟩ := (hh i).effective_domain_nonempty
    exact ⟨yi, (mem_effective_domain.mp hyi).ne⟩
  choose y hy using hy_exists
  exact ⟨y0, (mem_effective_domain.mp hy0).ne, y, hy⟩

/-- With closed proper convex head and constraint functions and nonnegative multipliers,
the explicit dual objective is different from positive infinity. Each scaled constraint
has a value below positive infinity, so its Fenchel conjugate avoids negative infinity. -/
lemma dualObjective_ne_top_of_nonneg
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (wStar : DualParameter m n n0 ni)
    (hnonneg : ∀ i : Fin m, 0 ≤ wStar.vStar i) :
    dualObjective data wStar ≠ (⊤ : EReal) := by
  have hhead_ne_bot : ERealConvex.fenchelConjugate data.h0 wStar.p0 ≠ (⊥ : EReal) := by
    -- Properness of `h₀` rules out `-∞` for its Fenchel conjugate.
    obtain ⟨y0, hy0⟩ := hh0.1.effective_domain_nonempty
    exact fenchelConjugate_ne_bot_of_exists_ne_top n0 data.h0
      ⟨y0, (mem_effective_domain.mp hy0).ne⟩ wStar.p0
  have hhead_ne_top :
      ((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
        ERealConvex.fenchelConjugate data.h0 wStar.p0) ≠ (⊤ : EReal) := by
    -- The head block is a finite affine term plus the negated conjugate.
    have hfinite_head :
        ((((data.α0 + (data.a0 ⬝ᵥ wStar.p0 : ℝ) : ℝ) : ℝ) : EReal)) ≠ (⊤ : EReal) :=
      EReal.coe_ne_top _
    rw [sub_eq_add_neg]
    refine EReal.add_ne_top ?_ ?_
    · simp
    simpa [EReal.neg_eq_top_iff] using hhead_ne_bot
  have htail_term_ne_top :
      ∀ i : Fin m,
        ((((data.α i * wStar.vStar i : ℝ) : EReal) +
              ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
            ERealConvex.fenchelConjugate
              (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
              (wStar.p i)) ≠ (⊤ : EReal) := by
    intro i
    obtain ⟨y, hy⟩ := (hh i).1.effective_domain_nonempty
    have hscaled_ne_top : ((wStar.vStar i : ℝ) : EReal) * data.h i y ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (by exact_mod_cast hnonneg i),
          Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hy).ne⟩
    have hconj_ne_bot :
        ERealConvex.fenchelConjugate
          (fun y => ((wStar.vStar i : ℝ) : EReal) * data.h i y) (wStar.p i) ≠ ⊥ :=
      fenchelConjugate_ne_bot_of_exists_ne_top (ni i) _ ⟨y, hscaled_ne_top⟩ (wStar.p i)
    -- Each tail block is again a finite affine term plus the negated conjugate.
    have hfinite_tail :
        ((((data.α i * wStar.vStar i + (data.a i ⬝ᵥ wStar.p i : ℝ) : ℝ) : ℝ) : EReal)) ≠
          (⊤ : EReal) :=
      EReal.coe_ne_top _
    rw [sub_eq_add_neg]
    refine EReal.add_ne_top ?_ ?_
    · simpa [EReal.coe_add, left_distrib] using hfinite_tail
    simpa [EReal.neg_eq_top_iff] using hconj_ne_bot
  have htail_ne_top :
      (∑ i : Fin m,
          ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
              ERealConvex.fenchelConjugate
                (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                (wStar.p i))) ≠ (⊤ : EReal) := by
    -- A finite sum of non-`⊤` tail blocks stays away from `⊤`.
    exact EReal.finset_sum_ne_top Finset.univ _ (fun i _ => htail_term_ne_top i)
  -- The explicit dual objective is the sum of the head block and the tail sum.
  rw [dualObjective]
  exact EReal.add_ne_top hhead_ne_top htail_ne_top

/-- Increasing one threshold by a nonnegative amount preserves feasibility and changes the
adjoint integrand by that amount times the corresponding multiplier. -/
private lemma integrand_add_threshold_single
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (w0 : Parameter m n n0 ni) (x0 : Fin n → ℝ)
    (hxFeas : x0 ∈ feasibleSet data w0)
    (i0 : Fin m) (t : ℝ) (ht : 0 ≤ t) :
    let w : Parameter m n n0 ni :=
      { v := w0.v + (Pi.single i0 t : Fin m → ℝ)
        p0 := w0.p0
        p := w0.p }
    bifunction data w x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
        (((dualPairing w wStar : ℝ) : EReal)) =
      (bifunction data w0 x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing w0 wStar : ℝ) : EReal))) +
        (((t * wStar.vStar i0 : ℝ) : EReal)) := by
  -- Raising one threshold coordinate preserves feasibility of the chosen witness point.
  dsimp
  have hfeas :
      x0 ∈ feasibleSet data
        { v := w0.v + (Pi.single i0 t : Fin m → ℝ), p0 := w0.p0, p := w0.p } := by
    intro j
    by_cases hj : j = i0
    · have hincReal : w0.v j ≤ w0.v j + t := by
        linarith
      have hincE : (((w0.v j : ℝ) : EReal)) ≤ (((w0.v j + t : ℝ) : EReal)) := by
        exact_mod_cast hincReal
      have hbase :
          data.h j ((data.A j).mulVec x0 + data.a j - w0.p j) +
              ((((data.aStar j ⬝ᵥ x0 : ℝ) + data.α j : ℝ) : EReal)) ≤
            (((w0.v j : ℝ) : EReal)) := hxFeas j
      have hgoal :
          data.h j ((data.A j).mulVec x0 + data.a j - w0.p j) +
              ((((data.aStar j ⬝ᵥ x0 : ℝ) + data.α j : ℝ) : EReal)) ≤
            (((w0.v j + t : ℝ) : EReal)) := le_trans hbase hincE
      simpa [hj] using hgoal
    · simpa [Pi.single_eq_of_ne hj] using (hxFeas j)
  have hpair :
      dualPairing
          { v := w0.v + (Pi.single i0 t : Fin m → ℝ), p0 := w0.p0, p := w0.p } wStar =
        dualPairing w0 wStar + t * wStar.vStar i0 := by
    -- Only the `v`-pairing changes along this ray.
    simp only [dualPairing]
    rw [add_dotProduct, single_dotProduct]
    ring
  -- Evaluate the bifunction at the preserved feasible point and simplify the affine increment.
  rw [bifunction, bifunction]
  have hIndicatorZero :
      extendedIndicator
          (feasibleSet data
            { v := w0.v + (Pi.single i0 t : Fin m → ℝ), p0 := w0.p0, p := w0.p }) x0 =
        (0 : EReal) := by
    exact extendedIndicator_of_mem hfeas
  have hIndicatorZero0 :
      extendedIndicator (feasibleSet data w0) x0 = (0 : EReal) := by
    exact extendedIndicator_of_mem hxFeas
  rw [hIndicatorZero, hIndicatorZero0, hpair]
  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- If the head and constraint functions are closed proper convex and a multiplier is negative,
the intermediate-program adjoint is negative infinity at every primal covector.
Increasing the corresponding feasible threshold gives a ray of values unbounded below. -/
lemma adjoint_eq_bot_of_exists_multiplier_neg
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (hneg : ∃ i0 : Fin m, wStar.vStar i0 < 0) :
    adjoint data xStar wStar = (⊥ : EReal) := by
  classical
  -- Show the defining infimum lies below every real number by following a feasible threshold ray.
  rw [adjoint, EReal.eq_bot_iff_forall_lt]
  intro y
  rcases hneg with ⟨i0, hi0neg⟩
  rcases
      exists_finiteWitnessFamily
        data hh0.1 (fun i => (hh i).1) with
    ⟨y0, hy0_ne_top, yWitness, hyWitness_ne_top⟩
  let x0 : Fin n → ℝ := 0
  let w0 : Parameter m n n0 ni :=
    parameterFromWitnesses data x0 y0 yWitness
  have hxFeas : x0 ∈ feasibleSet data w0 := by
    -- The witness points were chosen so that each affine constraint is active at `x = 0`.
    exact mem_feasibleSet_parameterFromWitnesses data x0 y0 yWitness hyWitness_ne_top
  have hy0_ne_bot : data.h0 y0 ≠ (⊥ : EReal) := hh0.1.ne_bot y0
  have hhead_ne_top :
      data.h0 y0 + ((((data.a0Star ⬝ᵥ x0 : ℝ) + data.α0 : ℝ) : EReal)) ≠ (⊤ : EReal) := by
    exact EReal.add_ne_top hy0_ne_top (EReal.coe_ne_top _)
  have hhead_ne_bot :
      data.h0 y0 + ((((data.a0Star ⬝ᵥ x0 : ℝ) + data.α0 : ℝ) : EReal)) ≠ (⊥ : EReal) := by
    exact EReal.add_ne_bot_iff.mpr ⟨hy0_ne_bot, EReal.coe_ne_bot _⟩
  let base : ℝ :=
    (data.h0 y0 + ((((data.a0Star ⬝ᵥ x0 : ℝ) + data.α0 : ℝ) : EReal))).toReal -
      (x0 ⬝ᵥ xStar : ℝ) + dualPairing w0 wStar
  let t : ℝ := |((base - y) / (-wStar.vStar i0))| + 1
  have hden : 0 < -wStar.vStar i0 := by
    linarith
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  have hratio :
      ((base - y) / (-wStar.vStar i0)) < t := by
    -- The chosen ray parameter strictly dominates the controlling quotient.
    dsimp [t]
    refine lt_of_le_of_lt (le_abs_self ((base - y) / (-wStar.vStar i0))) ?_
    linarith [abs_nonneg ((base - y) / (-wStar.vStar i0))]
  have hmul : (base - y) < t * (-wStar.vStar i0) := by
    exact (div_lt_iff₀ hden).mp hratio
  have hreal : base + t * wStar.vStar i0 < y := by
    linarith
  have hcoex0 :
      ((((data.h0 y0 + ((((data.a0Star ⬝ᵥ x0 : ℝ) + data.α0 : ℝ) : EReal))).toReal : ℝ) :
          EReal)) =
        data.h0 y0 + ((((data.a0Star ⬝ᵥ x0 : ℝ) + data.α0 : ℝ) : EReal)) := by
    exact EReal.coe_toReal (x := data.h0 y0 + ((((data.a0Star ⬝ᵥ x0 : ℝ) + data.α0 : ℝ) :
      EReal))) hhead_ne_top hhead_ne_bot
  let wRay : Parameter m n n0 ni :=
    { v := w0.v + (Pi.single i0 t : Fin m → ℝ)
      p0 := w0.p0
      p := w0.p }
  have hwitnessEval :
      bifunction data wRay x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing wRay wStar : ℝ) : EReal)) =
        (bifunction data w0 x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing w0 wStar : ℝ) : EReal))) +
          (((t * wStar.vStar i0 : ℝ) : EReal)) := by
    -- The previously established ray computation applies to the explicit feasible base point.
    simpa [w0, wRay] using
      integrand_add_threshold_single
        (data := data) (xStar := xStar) (wStar := wStar)
        (w0 := w0) (x0 := x0) (hxFeas := hxFeas) (i0 := i0) (t := t) ht
  have hwitnessLe :
      sInf
          (Set.range fun q : Parameter m n n0 ni × (Fin n → ℝ) =>
            bifunction data q.1 q.2 - (((q.2 ⬝ᵥ xStar : ℝ) : EReal)) +
              (((dualPairing q.1 wStar : ℝ) : EReal))) ≤
        (bifunction data w0 x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing w0 wStar : ℝ) : EReal))) +
          (((t * wStar.vStar i0 : ℝ) : EReal)) := by
    -- The infimum is bounded above by the value at the chosen ray witness.
    have hLePair :
        sInf
            (Set.range fun q : Parameter m n n0 ni × (Fin n → ℝ) =>
              bifunction data q.1 q.2 - (((q.2 ⬝ᵥ xStar : ℝ) : EReal)) +
                (((dualPairing q.1 wStar : ℝ) : EReal))) ≤
          bifunction data wRay x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing wRay wStar : ℝ) : EReal)) := by
      exact sInf_le ⟨(wRay, x0), rfl⟩
    exact hLePair.trans (le_of_eq hwitnessEval)
  have hbaseEval :
      bifunction data w0 x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing w0 wStar : ℝ) : EReal)) =
        (((base : ℝ) : EReal)) := by
    -- At the feasible witness, the bifunction reduces to the finite translated `h₀` value.
    have hIndicatorZero0 :
        extendedIndicator (feasibleSet data w0) x0 = (0 : EReal) := by
      exact extendedIndicator_of_mem hxFeas
    have hArg0 : data.A0.mulVec x0 + data.a0 - w0.p0 = y0 := by
      ext j
      simp [x0, w0, parameterFromWitnesses, sub_eq_add_neg,
        add_left_comm, add_comm]
    have hArg0' : data.h0 (data.A0.mulVec x0 + data.a0 - w0.p0) = data.h0 y0 := by
      rw [hArg0]
    rw [bifunction, hIndicatorZero0, hArg0', ← hcoex0]
    simp [base, x0, sub_eq_add_neg, add_comm]
  have htargetEq :
      (bifunction data w0 x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing w0 wStar : ℝ) : EReal))) +
          (((t * wStar.vStar i0 : ℝ) : EReal)) =
        (((base + t * wStar.vStar i0 : ℝ) : EReal)) := by
    rw [hbaseEval]
    simp [EReal.coe_add]
  have hltTarget :
      (((base + t * wStar.vStar i0 : ℝ) : EReal)) < ((y : ℝ) : EReal) := by
    exact_mod_cast hreal
  have hltWitness :
      (bifunction data w0 x0 - (((x0 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing w0 wStar : ℝ) : EReal))) +
          (((t * wStar.vStar i0 : ℝ) : EReal)) < ((y : ℝ) : EReal) := by
    rw [htargetEq]
    exact hltTarget
  exact lt_of_le_of_lt hwitnessLe hltWitness

/-- For closed proper convex head and constraint functions, failure of dual feasibility
under the balance equation forces a negative multiplier and hence an adjoint value
of negative infinity. -/
lemma adjoint_eq_bot_of_not_dualFeasible_of_balance
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (hnotfeas : ¬ dualFeasible data xStar wStar)
    (hbalance : dualBalance data wStar = xStar) :
    adjoint data xStar wStar = (⊥ : EReal) := by
  have hneg : ∃ i : Fin m, wStar.vStar i < 0 := by
    by_contra hneg
    push Not at hneg
    -- Once the balance identity is fixed, infeasibility can only come from a negative
    -- multiplier coordinate.
    exact hnotfeas ((dualFeasible_iff data xStar wStar).mpr ⟨hneg, hbalance⟩)
  -- The finished negative-multiplier ray argument now applies verbatim.
  exact adjoint_eq_bot_of_exists_multiplier_neg
    (data := data) (hh0 := hh0) (hh := hh) (xStar := xStar) (wStar := wStar) hneg

/-- The head affine terms combine into a single dot product against the primal point
and a constant term. -/
private lemma headAffineTerms_collect
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (x : Fin n → ℝ) (p0Star : Fin n0 → ℝ) :
    (((data.A0.mulVec x + data.a0) ⬝ᵥ p0Star : ℝ) + ((data.a0Star ⬝ᵥ x : ℝ) + data.α0)) =
      (x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec p0Star) : ℝ) +
        (data.α0 + (data.a0 ⬝ᵥ p0Star : ℝ)) := by
  have hMatrix :
      (((data.A0.mulVec x + data.a0) ⬝ᵥ p0Star : ℝ)) =
        ((x ⬝ᵥ data.A0.transpose.mulVec p0Star : ℝ) + (data.a0 ⬝ᵥ p0Star : ℝ)) := by
    -- Rewrite the translated matrix image into a linear term in `x` plus the constant shift.
    calc
      (((data.A0.mulVec x + data.a0) ⬝ᵥ p0Star : ℝ)) =
          (((data.A0.mulVec x) ⬝ᵥ p0Star : ℝ) + (data.a0 ⬝ᵥ p0Star : ℝ)) := by
            simp
      _ = ((x ⬝ᵥ data.A0.transpose.mulVec p0Star : ℝ) + (data.a0 ⬝ᵥ p0Star : ℝ)) := by
            exact congrArg (· + _) (by
              rw [Matrix.dotProduct_transpose_mulVec]; exact dotProduct_comm _ _)
  have hLinear :
      (x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec p0Star) : ℝ) =
        ((data.a0Star ⬝ᵥ x : ℝ) + (x ⬝ᵥ data.A0.transpose.mulVec p0Star : ℝ)) := by
    -- Expand the dot product against the summed coefficient and commute the first term.
    calc
      (x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec p0Star) : ℝ) =
          ((x ⬝ᵥ data.a0Star : ℝ) + (x ⬝ᵥ data.A0.transpose.mulVec p0Star : ℝ)) := by
            simp [dotProduct_add]
      _ = ((data.a0Star ⬝ᵥ x : ℝ) + (x ⬝ᵥ data.A0.transpose.mulVec p0Star : ℝ)) := by
            rw [dotProduct_comm]
  -- The remaining step is ordinary real arithmetic after the two dot-product rewrites.
  rw [hMatrix, hLinear]
  ring

/-- For a fixed constraint, the translated matrix pairing and weighted affine offset
combine into the dot product with the weighted constraint covector plus the
transposed matrix image, together with the constant affine term. -/
lemma constraintAffineTerms_collect
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (i : Fin m) (x : Fin n → ℝ) (lam : ℝ) (pStar : Fin (ni i) → ℝ) :
    (((data.A i).mulVec x + data.a i) ⬝ᵥ pStar : ℝ) +
        lam * ((data.aStar i ⬝ᵥ x : ℝ) + data.α i) =
      (x ⬝ᵥ (lam • data.aStar i + (data.A i).transpose.mulVec pStar) : ℝ) +
        (data.α i * lam + (data.a i ⬝ᵥ pStar : ℝ)) := by
  have hMatrix :
      (((data.A i).mulVec x + data.a i) ⬝ᵥ pStar : ℝ) =
        ((x ⬝ᵥ (data.A i).transpose.mulVec pStar : ℝ) + (data.a i ⬝ᵥ pStar : ℝ)) := by
    -- Rewrite the translated matrix image into the transpose-dot-product form.
    calc
      (((data.A i).mulVec x + data.a i) ⬝ᵥ pStar : ℝ) =
          (((data.A i).mulVec x) ⬝ᵥ pStar : ℝ) + (data.a i ⬝ᵥ pStar : ℝ) := by
            simp
      _ = ((x ⬝ᵥ (data.A i).transpose.mulVec pStar : ℝ) + (data.a i ⬝ᵥ pStar : ℝ)) := by
            exact congrArg (· + _) (by
              rw [Matrix.dotProduct_transpose_mulVec]; exact dotProduct_comm _ _)
  have hScaled :
      lam * ((data.aStar i ⬝ᵥ x : ℝ) + data.α i) =
        (x ⬝ᵥ (lam • data.aStar i) : ℝ) + data.α i * lam := by
    -- Move the scalar multiplier onto `aᵢ*` so that all `x`-linear terms share one dot product.
    calc
      lam * ((data.aStar i ⬝ᵥ x : ℝ) + data.α i) =
          lam * (data.aStar i ⬝ᵥ x : ℝ) + data.α i * lam := by
            ring
      _ = (x ⬝ᵥ (lam • data.aStar i) : ℝ) + data.α i * lam := by
            simp [dotProduct_comm, dotProduct_smul, smul_eq_mul]
  have hLinear :
      (x ⬝ᵥ (lam • data.aStar i + (data.A i).transpose.mulVec pStar) : ℝ) =
        (x ⬝ᵥ (lam • data.aStar i) : ℝ) + (x ⬝ᵥ (data.A i).transpose.mulVec pStar : ℝ) := by
    -- Expand the final collected coefficient of `x`.
    simp [dotProduct_add]
  -- After the affine terms are normalized, plain real arithmetic closes the identity.
  rw [hMatrix, hScaled, hLinear]
  ring

/-- At a fixed primal point, the extended indicator of feasibility equals the sum of
the zero-or-infinity indicators of the individual translated threshold inequalities. -/
lemma feasibleIndicator_eq_sum
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (x : Fin n → ℝ) (v : Fin m → ℝ) (p0 : Fin n0 → ℝ)
    (p : ∀ i : Fin m, Fin (ni i) → ℝ) :
    extendedIndicator (feasibleSet data
        ({ v := v, p0 := p0, p := p } : Parameter m n n0 ni)) x =
      ∑ i : Fin m,
        (if data.h i ((data.A i).mulVec x + data.a i - p i) +
            ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
              ((v i : ℝ) : EReal) then
            (0 : EReal)
          else
            (⊤ : EReal)) := by
  let C (i : Fin m) : Set (Fin n → ℝ) :=
    {y | data.h i ((data.A i).mulVec y + data.a i - p i) +
      (((data.aStar i ⬝ᵥ y : ℝ) + data.α i : ℝ) : EReal) ≤ (v i : EReal)}
  have hset : feasibleSet data ⟨v, p0, p⟩ = ⋂ i, C i := by
    ext y
    rw [mem_feasibleSet, Set.mem_iInter]
    rfl
  rw [hset, ← congrFun (sum_extendedIndicator_eq_iInter C) x]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi
    exact extendedIndicator_of_mem (show x ∈ C i from hi)
  · rename_i hi
    exact extendedIndicator_of_not_mem (show x ∉ C i from hi)

/-- The head and constraint linear terms, together with the subtracted primal pairing,
sum to the pairing with the difference between the dual balance and the primal covector. -/
lemma translationLinearTerms_collect
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (x xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni) :
    (((x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) : EReal)) +
      ∑ i : Fin m,
        (((x ⬝ᵥ
            ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) : ℝ) :
            EReal)) +
      (((-(x ⬝ᵥ xStar) : ℝ) : EReal)) =
    (((x ⬝ᵥ (dualBalance data wStar - xStar) : ℝ) : EReal)) := by
  have hsum :
      (∑ i : Fin m,
          (((x ⬝ᵥ
              ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
                ℝ) : EReal))) =
        ((((∑ i : Fin m,
              (x ⬝ᵥ
                ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
                  ℝ) : ℝ)) : ℝ) : EReal) := by
    exact (EReal.coe_finsetSum Finset.univ _).symm
  have hsumDot :
      (∑ i : Fin m,
          (x ⬝ᵥ
            ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
              ℝ)) =
        (x ⬝ᵥ
          ∑ i : Fin m,
            ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) : ℝ) := by
    -- The indexed linear contributions combine into one dot product with the finite sum of
    -- coefficients.
    simpa using
      (dotProduct_sum x Finset.univ
        (fun i : Fin m =>
          (wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i))).symm
  have hreal :
      (x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) +
          (∑ i : Fin m,
            (x ⬝ᵥ
              ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
                ℝ)) +
          (-(x ⬝ᵥ xStar : ℝ)) =
        (x ⬝ᵥ (dualBalance data wStar - xStar) : ℝ) := by
    -- Expand the balance vector and collect all `x`-linear coefficients in `ℝ`.
    rw [hsumDot]
    simp [dualBalance, dotProduct_add,
      Finset.sum_add_distrib, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Lift the collected real identity back to `EReal`.
  rw [hsum]
  let a : ℝ := x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0)
  let b : ℝ :=
    ∑ i : Fin m,
      (x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) : ℝ)
  let d : ℝ := -(x ⬝ᵥ xStar : ℝ)
  have hcoe :
      (((a : ℝ) : EReal) + (((b : ℝ) : EReal)) + (((d : ℝ) : EReal))) =
        ((((a + b + d : ℝ)) : ℝ) : EReal) := by
    simp [a, b, d, EReal.coe_add, add_assoc]
  rw [hcoe]
  simpa [a, b, d] using congrArg (fun t : ℝ => ((t : ℝ) : EReal)) hreal

/-- At a fixed primal point, the infimum over the head translation is its affine
contribution minus the Fenchel conjugate of the head function at the head covector. -/
lemma headBlock_iInf_eq_linear_sub_conjugate
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (x : Fin n → ℝ)
    (wStar : DualParameter m n n0 ni) :
    (⨅ p0 : Fin n0 → ℝ,
        data.h0 (data.A0.mulVec x + data.a0 - p0) +
          ((((data.a0Star ⬝ᵥ x : ℝ) + data.α0 : ℝ) : EReal)) +
          (((p0 ⬝ᵥ wStar.p0 : ℝ) : EReal))) =
      (((x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) : EReal)) +
        ((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
          ERealConvex.fenchelConjugate data.h0 wStar.p0) := by
  let c : ℝ := (data.a0Star ⬝ᵥ x : ℝ) + data.α0
  have hSplit :
      (⨅ p0 : Fin n0 → ℝ,
          data.h0 (data.A0.mulVec x + data.a0 - p0) +
            ((((data.a0Star ⬝ᵥ x : ℝ) + data.α0 : ℝ) : EReal)) +
            (((p0 ⬝ᵥ wStar.p0 : ℝ) : EReal))) =
        (⨅ p0 : Fin n0 → ℝ,
          (data.h0 (data.A0.mulVec x + data.a0 - p0) +
              (((p0 ⬝ᵥ wStar.p0 : ℝ) : EReal))) +
            ((c : ℝ) : EReal)) := by
    -- The finite head constant can be reassociated to the right of the `p₀`-dependent block.
    refine iInf_congr ?_
    intro p0
    simp [c, add_assoc, add_left_comm, add_comm]
  have hAffine :
      (((data.A0.mulVec x + data.a0) ⬝ᵥ wStar.p0 : ℝ) + c) =
        (x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) +
          (data.α0 + (data.a0 ⬝ᵥ wStar.p0 : ℝ)) := by
    -- The real affine pieces match the displayed coefficient of `x` and constant term.
    simpa [c, add_assoc, add_left_comm, add_comm] using
      headAffineTerms_collect data x wStar.p0
  let q := data.A0.mulVec x + data.a0
  let e : (Fin n0 → ℝ) ≃ (Fin n0 → ℝ) :=
    { toFun := fun p0 => q - p0
      invFun := fun y => q - y
      left_inv := fun p0 => sub_sub_cancel q p0
      right_inv := fun y => sub_sub_cancel q y }
  have hReindex :
      (⨅ p0 : Fin n0 → ℝ, data.h0 (q - p0) + ((p0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) =
      (⨅ y : Fin n0 → ℝ, (data.h0 y - ((y ⬝ᵥ wStar.p0 : ℝ) : EReal)) +
        ((q ⬝ᵥ wStar.p0 : ℝ) : EReal)) := by
    refine Equiv.iInf_congr e ?_
    intro p0
    symm
    change data.h0 (e p0) + ((p0 ⬝ᵥ wStar.p0 : ℝ) : EReal) = _
    have hDot : (p0 ⬝ᵥ wStar.p0 : ℝ) =
        -(e p0 ⬝ᵥ wStar.p0 : ℝ) + (q ⬝ᵥ wStar.p0 : ℝ) := by
      change (p0 ⬝ᵥ wStar.p0 : ℝ) = -((q - p0) ⬝ᵥ wStar.p0 : ℝ) + (q ⬝ᵥ wStar.p0 : ℝ)
      rw [sub_dotProduct]
      ring
    simp only [hDot, EReal.coe_add, EReal.coe_neg, sub_eq_add_neg, add_assoc]
  -- Pull the finite constants through the two infima.
  rw [hSplit, ← iInf_add_real_eq _ c, hReindex,
    ← iInf_add_real_eq _ (q ⬝ᵥ wStar.p0), ERealConvex.fenchelConjugate_eq_neg_iInf]
  simp only [sub_eq_add_neg, neg_neg]
  rw [add_assoc, ← EReal.coe_add, hAffine]
  simp [EReal.coe_add, add_assoc, add_left_comm, add_comm]

/-- Multiplying a finite `EReal` value shifted by a real constant by
another real scalar can be normalized entirely inside `ℝ`. -/
private lemma finite_mul_add_real
    {lam c : ℝ} {a : EReal}
    (ha_bot : a ≠ (⊥ : EReal)) (ha_top : a < (⊤ : EReal)) :
    (((lam : ℝ) : EReal) * (a + ((c : ℝ) : EReal))) =
      ((((lam : ℝ) : EReal) * a) + (((lam * c : ℝ) : EReal))) := by
  have hcoe : (((a.toReal : ℝ)) : EReal) = a := by
    exact EReal.coe_toReal (x := a) ((lt_top_iff_ne_top).1 ha_top) ha_bot
  -- Once the finite value is rewritten via `toReal`, the claim is just real distributivity.
  rw [← hcoe]
  change ((((lam * (a.toReal + c) : ℝ)) : ℝ) : EReal) =
    ((((lam * a.toReal + lam * c : ℝ)) : ℝ) : EReal)
  simp [mul_add]

/-- For a fixed constraint index `i`, minimizing over the mixed block
`(vᵢ, pᵢ)` first removes the scalar threshold and then collapses the translated affine block to
the displayed linear term plus the corresponding summand of the explicit dual objective. -/
private lemma constraintBlock_iInf
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ)
    (x : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (i : Fin m) (hnonneg_i : 0 ≤ wStar.vStar i) :
    (⨅ q : ℝ × (Fin (ni i) → ℝ),
        (if data.h i ((data.A i).mulVec x + data.a i - q.2) +
              ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
            ((q.1 : ℝ) : EReal) then
            (0 : EReal)
          else
            (⊤ : EReal)) +
          (((q.1 * wStar.vStar i : ℝ) : EReal)) +
          (((q.2 ⬝ᵥ wStar.p i : ℝ) : EReal))) =
      (((x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) : ℝ) :
          EReal)) +
        ((((data.α i * wStar.vStar i : ℝ) : EReal) +
              ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
          ERealConvex.fenchelConjugate
            (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
            (wStar.p i)) := by
  let c : ℝ := (data.aStar i ⬝ᵥ x : ℝ) + data.α i
  let g : (Fin (ni i) → ℝ) → EReal := fun y => data.h i y + ((c : ℝ) : EReal)
  have hg_bot : ∀ y : Fin (ni i) → ℝ, g y ≠ (⊥ : EReal) := by
    intro y
    have hcoe : (((data.h i y).toReal : ℝ) : EReal) = data.h i y := by
      exact EReal.coe_toReal (x := data.h i y)
        ((lt_top_iff_ne_top).1
          (constraint_lt_top_of_fullDomain
            (data := data) (i := i) (y := y) (hdomi := hdom i)))
        ((hh i).1.ne_bot y)
    have hgEq : g y = ((((data.h i y).toReal + c : ℝ)) : EReal) := by
      calc
        g y = (((data.h i y).toReal : ℝ) : EReal) + ((c : ℝ) : EReal) := by
          simpa [g] using congrArg (fun t : EReal => t + ((c : ℝ) : EReal)) hcoe.symm
        _ = ((((data.h i y).toReal + c : ℝ)) : EReal) := by simp [EReal.coe_add]
    rw [hgEq]
    exact EReal.coe_ne_bot _
  have hg_top : ∀ y : Fin (ni i) → ℝ, g y < (⊤ : EReal) := by
    intro y
    exact EReal.add_lt_top
      (ne_of_lt (constraint_lt_top_of_fullDomain
        (data := data) (i := i) (y := y) (hdomi := hdom i)))
      (EReal.coe_ne_top _)
  have hscaled_split :
      (⨅ y : Fin (ni i) → ℝ,
          ((((wStar.vStar i : ℝ) : EReal) * g ((data.A i).mulVec x + data.a i - y)) +
            (((y ⬝ᵥ wStar.p i : ℝ) : EReal)))) =
        (⨅ y : Fin (ni i) → ℝ,
          ((((wStar.vStar i : ℝ) : EReal) *
                data.h i ((data.A i).mulVec x + data.a i - y)) +
              (((y ⬝ᵥ wStar.p i : ℝ) : EReal))) +
            (((wStar.vStar i * c : ℝ) : EReal))) := by
    refine iInf_congr ?_
    intro y
    have hscale :
        (((wStar.vStar i : ℝ) : EReal) *
            (data.h i ((data.A i).mulVec x + data.a i - y) + ((c : ℝ) : EReal))) =
          ((((wStar.vStar i : ℝ) : EReal) * data.h i ((data.A i).mulVec x + data.a i - y)) +
            (((wStar.vStar i * c : ℝ) : EReal))) := by
      exact finite_mul_add_real
        (lam := wStar.vStar i) (c := c)
        ((hh i).1.ne_bot ((data.A i).mulVec x + data.a i - y))
        (constraint_lt_top_of_fullDomain
          (data := data) (i := i) (y := (data.A i).mulVec x + data.a i - y)
          (hdomi := hdom i))
    -- Normalize the shifted scaled block so the weighted constant becomes an explicit addend.
    calc
      ((((wStar.vStar i : ℝ) : EReal) * g ((data.A i).mulVec x + data.a i - y)) +
            (((y ⬝ᵥ wStar.p i : ℝ) : EReal))) =
          ((((wStar.vStar i : ℝ) : EReal) *
                (data.h i ((data.A i).mulVec x + data.a i - y) + ((c : ℝ) : EReal))) +
              (((y ⬝ᵥ wStar.p i : ℝ) : EReal))) := by
                simp [g]
      _ =
          (((((wStar.vStar i : ℝ) : EReal) * data.h i ((data.A i).mulVec x + data.a i - y)) +
                (((wStar.vStar i * c : ℝ) : EReal))) +
              (((y ⬝ᵥ wStar.p i : ℝ) : EReal))) := by
                rw [hscale]
      _ =
          (((((wStar.vStar i : ℝ) : EReal) * data.h i ((data.A i).mulVec x + data.a i - y)) +
                (((y ⬝ᵥ wStar.p i : ℝ) : EReal))) +
              (((wStar.vStar i * c : ℝ) : EReal))) := by
                simp [add_left_comm, add_comm]
  have hAffine :
      ((((data.A i).mulVec x + data.a i) ⬝ᵥ wStar.p i : ℝ) + (wStar.vStar i * c)) =
        (x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) : ℝ) +
          (data.α i * wStar.vStar i + (data.a i ⬝ᵥ wStar.p i : ℝ)) := by
    -- The remaining real affine terms are exactly the indexed collection identity.
    simpa [c, mul_add, add_assoc, add_left_comm, add_comm] using
      constraintAffineTerms_collect data i x (wStar.vStar i)
        (wStar.p i)
  -- First eliminate the scalar threshold, then pull out the weighted finite constant and collapse
  -- the translated affine block for the scaled function.
  have hthreshold :
      (⨅ q : ℝ × (Fin (ni i) → ℝ),
          (if g ((data.A i).mulVec x + data.a i - q.2) ≤ (q.1 : EReal) then 0 else ⊤) +
            ((q.1 * wStar.vStar i : ℝ) : EReal) + ((q.2 ⬝ᵥ wStar.p i : ℝ) : EReal)) =
        (⨅ y : Fin (ni i) → ℝ,
          (wStar.vStar i : EReal) * g ((data.A i).mulVec x + data.a i - y) +
            ((y ⬝ᵥ wStar.p i : ℝ) : EReal)) := by
    rw [iInf_prod, iInf_comm]
    refine iInf_congr fun y => ?_
    dsimp only
    rw [← iInf_add_real_eq,
      EReal.iInf_threshold_add_mul_of_finite _ (hg_bot _) (hg_top _) _ hnonneg_i]
  change (⨅ q : ℝ × (Fin (ni i) → ℝ),
      (if g ((data.A i).mulVec x + data.a i - q.2) ≤ (q.1 : EReal) then 0 else ⊤) +
        ((q.1 * wStar.vStar i : ℝ) : EReal) + ((q.2 ⬝ᵥ wStar.p i : ℝ) : EReal)) = _
  rw [hthreshold, hscaled_split, ← iInf_add_real_eq,
    ERealConvex.iInf_translate_add_dotProduct
      (fun y => (wStar.vStar i : EReal) * data.h i y)]
  rw [sub_eq_add_neg]
  calc
    ((((data.A i).mulVec x + data.a i) ⬝ᵥ wStar.p i : ℝ) : EReal) +
          -ERealConvex.fenchelConjugate
            (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
            (wStar.p i) +
        (((wStar.vStar i * c : ℝ) : EReal)) =
      (((((((data.A i).mulVec x + data.a i) ⬝ᵥ wStar.p i : ℝ) + (wStar.vStar i * c) : ℝ)) :
            ℝ) : EReal) +
        -ERealConvex.fenchelConjugate
          (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
          (wStar.p i) := by
            simp [EReal.coe_add, add_assoc, add_left_comm, add_comm]
    _ =
      (((x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
            ℝ) : EReal)) +
        ((((data.α i * wStar.vStar i : ℝ) : EReal) +
              ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) +
          -ERealConvex.fenchelConjugate
            (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
            (wStar.p i)) := by
            simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using
              congrArg
                (fun t : ℝ =>
                  ((t : ℝ) : EReal) +
                    -ERealConvex.fenchelConjugate
                      (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                      (wStar.p i))
                hAffine
    _ =
      (((x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
            ℝ) : EReal)) +
        ((((data.α i * wStar.vStar i : ℝ) : EReal) +
              ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
          ERealConvex.fenchelConjugate
            (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
            (wStar.p i)) := by
            rw [sub_eq_add_neg]

/-- The nested infimum over the scalar thresholds and dependent
translation family can be reindexed as a single dependent family of coordinate pairs. -/
private lemma iInf_constraintPairs
    {m : ℕ} {β : Fin m → Type*}
    (H : ∀ i : Fin m, ℝ → β i → EReal) :
    (⨅ v : Fin m → ℝ, ⨅ p : ∀ i : Fin m, β i,
        ∑ i : Fin m, H i (v i) (p i)) =
      (⨅ z : ∀ i : Fin m, ℝ × β i,
        ∑ i : Fin m, H i (z i).1 (z i).2) := by
  let e : ((Fin m → ℝ) × ((i : Fin m) → β i)) ≃ ((i : Fin m) → ℝ × β i) :=
    { toFun := fun q i => (q.1 i, q.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← iInf_prod (f := fun q : (Fin m → ℝ) × ((i : Fin m) → β i) =>
    ∑ i : Fin m, H i (q.1 i) (q.2 i))]
  exact Equiv.iInf_congr e (fun _ => rfl)

/-- After fixing the primal point `x`, the infimum over the indexed
constraint thresholds and translations packages into the finite sum of the blockwise constraint
formulas. -/
private lemma tailBlock_iInf
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ)
    (x : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (hnonneg : ∀ i : Fin m, 0 ≤ wStar.vStar i) :
    (⨅ v : Fin m → ℝ,
        ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
          extendedIndicator (feasibleSet data
              ({ v := v, p0 := (0 : Fin n0 → ℝ), p := p } :
                Parameter m n n0 ni)) x +
            (((v ⬝ᵥ wStar.vStar : ℝ) : EReal)) +
            ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal))) =
      ∑ i : Fin m,
        ((((x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
              ℝ) : EReal)) +
          ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
            ERealConvex.fenchelConjugate
              (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
              (wStar.p i))) := by
  let block : ∀ i : Fin m, ℝ → (Fin (ni i) → ℝ) → EReal := fun i v p =>
    (if data.h i ((data.A i).mulVec x + data.a i - p) +
          ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
        ((v : ℝ) : EReal) then
      (0 : EReal)
    else
      (⊤ : EReal)) +
      (((v * wStar.vStar i : ℝ) : EReal)) +
      (((p ⬝ᵥ wStar.p i : ℝ) : EReal))
  have hfinite_block :
      ∀ i : Fin m, ∃ q : ℝ × (Fin (ni i) → ℝ), block i q.1 q.2 < (⊤ : EReal) := by
    intro i
    let c : ℝ := (data.aStar i ⬝ᵥ x : ℝ) + data.α i
    have hvalue_top :
        data.h i ((data.A i).mulVec x + data.a i) < (⊤ : EReal) := by
      exact constraint_lt_top_of_fullDomain
        (data := data) (i := i) (y := (data.A i).mulVec x + data.a i) (hdomi := hdom i)
    have hterm_ne_top :
        data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal) ≠ (⊤ : EReal) :=
      EReal.add_ne_top (ne_of_lt hvalue_top) (EReal.coe_ne_top _)
    refine ⟨(((data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal)).toReal),
        (0 : Fin (ni i) → ℝ)), ?_⟩
    have hle :
        data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal) ≤
          ((((data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal)).toReal : ℝ)) :
            EReal) := by
      simpa using
        EReal.le_coe_toReal
          (x := data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal))
          hterm_ne_top
    have hblock :
        block i (data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal)).toReal
            (0 : Fin (ni i) → ℝ) =
          ((((data.h i ((data.A i).mulVec x + data.a i) + ((c : ℝ) : EReal)).toReal *
              wStar.vStar i : ℝ) : EReal)) := by
      have hcoec :
          (((c : ℝ) : EReal)) =
            (((data.aStar i ⬝ᵥ x : ℝ) : EReal) + ((data.α i : ℝ) : EReal)) := by
        simp [c, EReal.coe_add]
      have hle' :
          data.h i ((data.A i).mulVec x + data.a i) +
              ((((data.aStar i ⬝ᵥ x : ℝ) : EReal) + ((data.α i : ℝ) : EReal))) ≤
            ((((data.h i ((data.A i).mulVec x + data.a i) +
                  ((((data.aStar i ⬝ᵥ x : ℝ) : EReal) + ((data.α i : ℝ) : EReal)))).toReal :
                  ℝ)) :
              EReal) := by
        simpa [hcoec, add_assoc] using hle
      have hif :
          (if data.h i ((data.A i).mulVec x + data.a i) +
                ((((data.aStar i ⬝ᵥ x : ℝ) : EReal) + ((data.α i : ℝ) : EReal))) ≤
              ((((data.h i ((data.A i).mulVec x + data.a i) +
                    ((((data.aStar i ⬝ᵥ x : ℝ) : EReal) + ((data.α i : ℝ) : EReal)))).toReal :
                    ℝ)) :
                EReal) then
              (0 : EReal)
            else
              (⊤ : EReal)) = 0 := by
        simp [hle']
      simp [block, c, hcoec, hif, add_assoc]
    rw [hblock]
    exact (lt_top_iff_ne_top).2 (EReal.coe_ne_top _)
  -- Normalize the tail integrand into coordinate blocks, then split the dependent family infimum
  -- into the sum of the individual block infima.
  calc
    (⨅ v : Fin m → ℝ,
        ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
          extendedIndicator (feasibleSet data
              ({ v := v, p0 := (0 : Fin n0 → ℝ), p := p } :
                Parameter m n n0 ni)) x +
            (((v ⬝ᵥ wStar.vStar : ℝ) : EReal)) +
            ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal))) =
      (⨅ v : Fin m → ℝ,
        ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
          ∑ i : Fin m, block i (v i) (p i)) := by
            refine iInf_congr ?_
            intro v
            refine iInf_congr ?_
            intro p
            calc
              extendedIndicator (feasibleSet data
                    ({ v := v, p0 := (0 : Fin n0 → ℝ), p := p } :
                      Parameter m n n0 ni)) x +
                  (((v ⬝ᵥ wStar.vStar : ℝ) : EReal)) +
                  ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal)) =
                (∑ i : Fin m,
                    (if data.h i ((data.A i).mulVec x + data.a i - p i) +
                          ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
                        ((v i : ℝ) : EReal) then
                        (0 : EReal)
                      else
                        (⊤ : EReal))) +
                  ((((∑ i : Fin m, v i * wStar.vStar i : ℝ)) : ℝ) : EReal) +
                  ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal)) := by
                    rw [feasibleIndicator_eq_sum data x v 0 p]
                    simp [dotProduct]
              _ =
                (∑ i : Fin m,
                    (if data.h i ((data.A i).mulVec x + data.a i - p i) +
                          ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
                        ((v i : ℝ) : EReal) then
                        (0 : EReal)
                      else
                        (⊤ : EReal))) +
                  ∑ i : Fin m, (((v i * wStar.vStar i : ℝ) : EReal)) +
                  ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal)) := by
                    rw [EReal.coe_finsetSum]
              _ =
                (∑ i : Fin m,
                    ((if data.h i ((data.A i).mulVec x + data.a i - p i) +
                          ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
                        ((v i : ℝ) : EReal) then
                        (0 : EReal)
                      else
                        (⊤ : EReal)) +
                      (((v i * wStar.vStar i : ℝ) : EReal)))) +
                  ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal)) := by
                    rw [← Finset.sum_add_distrib]
              _ =
                ∑ i : Fin m,
                  (((if data.h i ((data.A i).mulVec x + data.a i - p i) +
                        ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≤
                      ((v i : ℝ) : EReal) then
                      (0 : EReal)
                    else
                      (⊤ : EReal)) +
                    (((v i * wStar.vStar i : ℝ) : EReal))) +
                    (((p i ⬝ᵥ wStar.p i : ℝ) : EReal))) := by
                      rw [← Finset.sum_add_distrib]
              _ =
                ∑ i : Fin m, block i (v i) (p i) := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      simp [block, add_assoc]
    _ =
      (⨅ z : ∀ i : Fin m, ℝ × (Fin (ni i) → ℝ),
          ∑ i : Fin m, block i (z i).1 (z i).2) := by
            simpa [block] using
              iInf_constraintPairs
                (H := block)
    _ =
      ∑ i : Fin m, (⨅ q : ℝ × (Fin (ni i) → ℝ), block i q.1 q.2) := by
            let gPair : ∀ i : Fin m, (ℝ × (Fin (ni i) → ℝ)) → EReal := fun i q =>
              block i q.1 q.2
            have hgPair :
                (⨅ z : ∀ i : Fin m, ℝ × (Fin (ni i) → ℝ),
                    ∑ i : Fin m, block i (z i).1 (z i).2) =
                  (⨅ z : ∀ i : Fin m, ℝ × (Fin (ni i) → ℝ),
                    ∑ i : Fin m, gPair i (z i)) := by
              simp [gPair]
            rw [hgPair]
            simpa [gPair] using
              EReal.iInf_sum_pi_eq_sum_iInf_of_exists_lt_top
                (g := gPair) (hfinite := hfinite_block)
    _ =
      ∑ i : Fin m,
        ((((x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
              ℝ) : EReal)) +
          ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
            ERealConvex.fenchelConjugate
              (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
              (wStar.p i))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simpa [block] using
              constraintBlock_iInf
                (data := data) (hh := hh) (hdom := hdom) (x := x) (wStar := wStar)
                (i := i) (hnonneg_i := hnonneg i)

/-- For closed proper convex program functions with full constraint effective domains and
nonnegative multipliers, minimizing over the perturbation at a fixed primal point `x` gives
the explicit dual objective plus the pairing of `x` with the balance residual. -/
lemma iInf_parameter_eq_linear_add_dualObjective
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ) :
    ∀ x : Fin n → ℝ, ∀ xStar : Fin n → ℝ,
      ∀ wStar : DualParameter m n n0 ni,
        (∀ i : Fin m, 0 ≤ wStar.vStar i) →
          (⨅ w : Parameter m n n0 ni,
              bifunction data w x -
                (((x ⬝ᵥ xStar : ℝ) : EReal)) +
                (((dualPairing w wStar : ℝ) : EReal))) =
            (((x ⬝ᵥ
                (dualBalance data wStar - xStar) : ℝ) :
                EReal)) +
              dualObjective data wStar := by
  intro x xStar wStar hnonneg
  let p0Block : (Fin n0 → ℝ) → EReal := fun p0 =>
    data.h0 (data.A0.mulVec x + data.a0 - p0) +
      ((((data.a0Star ⬝ᵥ x : ℝ) + data.α0 : ℝ) : EReal)) +
      (((p0 ⬝ᵥ wStar.p0 : ℝ) : EReal))
  let tailBlock : (Fin m → ℝ) → (∀ i : Fin m, Fin (ni i) → ℝ) → EReal := fun v p =>
    extendedIndicator (feasibleSet data
        ({ v := v, p0 := (0 : Fin n0 → ℝ), p := p } :
          Parameter m n n0 ni)) x +
      (((v ⬝ᵥ wStar.vStar : ℝ) : EReal)) +
      ∑ i : Fin m, (((p i ⬝ᵥ wStar.p i : ℝ) : EReal))
  let tailBlockProd :
      ((Fin m → ℝ) × (∀ i : Fin m, Fin (ni i) → ℝ)) → EReal := fun q =>
    tailBlock q.1 q.2
  have hfinite_p0 : ∃ p0 : Fin n0 → ℝ, p0Block p0 < (⊤ : EReal) := by
    obtain ⟨y0, hy0⟩ := hh0.1.effective_domain_nonempty
    have hy0_ne_top := (mem_effective_domain.mp hy0).ne
    refine ⟨data.A0.mulVec x + data.a0 - y0, ?_⟩
    have hy0_top : data.h0 y0 < (⊤ : EReal) := (lt_top_iff_ne_top).2 hy0_ne_top
    have hsum1 :
        data.h0 y0 + ((((data.a0Star ⬝ᵥ x : ℝ) + data.α0 : ℝ) : EReal)) < (⊤ : EReal) := by
      exact EReal.add_lt_top (ne_of_lt hy0_top) (EReal.coe_ne_top _)
    have hsum2 :
        data.h0 y0 + ((((data.a0Star ⬝ᵥ x : ℝ) + data.α0 : ℝ) : EReal)) +
            ((((data.A0.mulVec x + data.a0 - y0) ⬝ᵥ wStar.p0 : ℝ) : EReal)) < (⊤ : EReal) := by
      exact EReal.add_lt_top (ne_of_lt hsum1) (EReal.coe_ne_top _)
    -- Choosing `p₀ = A₀x + a₀ - y₀` turns the translated argument of `h₀` back into `y₀`.
    simpa [p0Block, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum2
  have hfinite_tail :
      ∃ q : (Fin m → ℝ) × (∀ i : Fin m, Fin (ni i) → ℝ), tailBlockProd q < (⊤ : EReal) := by
    let c : Fin m → ℝ := fun i => (data.aStar i ⬝ᵥ x : ℝ) + data.α i
    let v0 : Fin m → ℝ := fun i =>
      (data.h i ((data.A i).mulVec x + data.a i) + ((c i : ℝ) : EReal)).toReal
    let pZero : ∀ i : Fin m, Fin (ni i) → ℝ := fun i => 0
    have hx_feas :
        x ∈ feasibleSet data
          ({ v := v0, p0 := (0 : Fin n0 → ℝ), p := pZero } :
            Parameter m n n0 ni) := by
      intro i
      have hvalue_top :
          data.h i ((data.A i).mulVec x + data.a i) < (⊤ : EReal) := by
        exact constraint_lt_top_of_fullDomain
          (data := data) (i := i) (y := (data.A i).mulVec x + data.a i) (hdomi := hdom i)
      have hterm_ne_top :
          data.h i ((data.A i).mulVec x + data.a i) + ((c i : ℝ) : EReal) ≠ (⊤ : EReal) :=
        EReal.add_ne_top (ne_of_lt hvalue_top) (EReal.coe_ne_top _)
      have hle :
          data.h i ((data.A i).mulVec x + data.a i) + ((c i : ℝ) : EReal) ≤
            (((v0 i : ℝ) : EReal)) := by
        simpa [v0] using
          EReal.le_coe_toReal
            (x := data.h i ((data.A i).mulVec x + data.a i) + ((c i : ℝ) : EReal))
            hterm_ne_top
      simpa [feasibleSet, pZero, c, sub_eq_add_neg] using hle
    refine ⟨(v0, pZero), ?_⟩
    have hvalue :
        tailBlockProd (v0, pZero) = (((v0 ⬝ᵥ wStar.vStar : ℝ) : EReal)) := by
      -- At the witness, the indicator vanishes and every translated-coordinate pairing is zero.
      simp [tailBlockProd, tailBlock, pZero, extendedIndicator_of_mem hx_feas]
    rw [hvalue]
    exact (lt_top_iff_ne_top).2 (EReal.coe_ne_top _)
  have hsplit_integrand :
      (⨅ w : Parameter m n n0 ni,
          bifunction data w x -
            (((x ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing w wStar : ℝ) : EReal))) =
        (⨅ v : Fin m → ℝ,
          ⨅ p0 : Fin n0 → ℝ,
            ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
              p0Block p0 + tailBlock v p +
                (((-(x ⬝ᵥ xStar) : ℝ) : EReal))) := by
    rw [iInf_parameter_eq
      (H := fun w : Parameter m n n0 ni =>
        bifunction data w x -
          (((x ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing w wStar : ℝ) : EReal)))]
    refine iInf_congr ?_
    intro v
    refine iInf_congr ?_
    intro p0
    refine iInf_congr ?_
    intro p
    have hIndicator :
        extendedIndicator (feasibleSet data
            ({ v := v, p0 := p0, p := p } : Parameter m n n0 ni)) x =
          extendedIndicator (feasibleSet data
            ({ v := v, p0 := (0 : Fin n0 → ℝ), p := p } :
              Parameter m n n0 ni)) x := by
      rfl
    -- This is exactly the pointwise decomposition into the head block, the tail block, and
    -- the outer subtraction `-⟪x, x*⟫`.
    rw [bifunction, dualPairing, hIndicator, sub_eq_add_neg]
    rw [EReal.coe_add, EReal.coe_add]
    rw [EReal.coe_finsetSum]
    simp [p0Block, tailBlock, add_assoc, add_left_comm, add_comm]
  have hswap_p0 :
      (⨅ v : Fin m → ℝ,
          ⨅ p0 : Fin n0 → ℝ,
            ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
              p0Block p0 + tailBlock v p +
                (((-(x ⬝ᵥ xStar) : ℝ) : EReal))) =
        (⨅ p0 : Fin n0 → ℝ,
          ⨅ v : Fin m → ℝ,
            ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
              p0Block p0 + tailBlock v p +
                (((-(x ⬝ᵥ xStar) : ℝ) : EReal))) := iInf_comm
  -- Separate the head and constraint infima, then collect their linear terms.
  calc
    (⨅ w : Parameter m n n0 ni,
        bifunction data w x -
          (((x ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing w wStar : ℝ) : EReal))) =
      (⨅ p0 : Fin n0 → ℝ,
        ⨅ v : Fin m → ℝ,
          ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
            p0Block p0 + tailBlock v p +
              (((-(x ⬝ᵥ xStar) : ℝ) : EReal))) := by
            rw [hsplit_integrand, hswap_p0]
    _ =
      ((⨅ p0 : Fin n0 → ℝ, p0Block p0) +
          (⨅ v : Fin m → ℝ, ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ, tailBlock v p)) +
        (((-(x ⬝ᵥ xStar) : ℝ) : EReal)) := by
            calc
              _ = (⨅ q : (Fin n0 → ℝ) × ((Fin m → ℝ) × ((i : Fin m) → Fin (ni i) → ℝ)),
                  p0Block q.1 + tailBlockProd q.2 + ((-(x ⬝ᵥ xStar) : ℝ) : EReal)) := by
                simp only [iInf_prod, tailBlockProd]
              _ = _ := by
                rw [← iInf_add_real_eq,
                  EReal.iInf_prod_add_of_exists_lt_top p0Block tailBlockProd hfinite_p0 hfinite_tail]
                simp only [tailBlockProd, iInf_prod]
    _ =
      ((((x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) : EReal)) +
          ((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
            ERealConvex.fenchelConjugate data.h0 wStar.p0)) +
        (∑ i : Fin m,
          ((((x ⬝ᵥ ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
                ℝ) : EReal)) +
            ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                  ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
              ERealConvex.fenchelConjugate
                (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                (wStar.p i)))) +
        (((-(x ⬝ᵥ xStar) : ℝ) : EReal)) := by
            rw [headBlock_iInf_eq_linear_sub_conjugate
              (data := data) (x := x) (wStar := wStar)]
            rw [tailBlock_iInf
              (data := data) (hh := hh) (hdom := hdom) (x := x) (wStar := wStar)
              (hnonneg := hnonneg)]
    _ =
      ((((x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) : EReal)) +
          ∑ i : Fin m,
            (((x ⬝ᵥ
                ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
                  ℝ) : EReal)) +
          (((-(x ⬝ᵥ xStar) : ℝ) : EReal))) +
        (((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
            ERealConvex.fenchelConjugate data.h0 wStar.p0) +
        ∑ i : Fin m,
            ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                  ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
              ERealConvex.fenchelConjugate
                (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                (wStar.p i))) := by
            let A : EReal :=
              (((x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) : EReal))
            let B : EReal :=
              ((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
                ERealConvex.fenchelConjugate data.h0 wStar.p0)
            let C : EReal :=
              ∑ i : Fin m,
                (((x ⬝ᵥ
                    ((wStar.vStar i) • data.aStar i + (data.A i).transpose.mulVec (wStar.p i)) :
                      ℝ) : EReal))
            let D : EReal :=
              ∑ i : Fin m,
                ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                      ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
                  ERealConvex.fenchelConjugate
                    (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                    (wStar.p i))
            let E : EReal := (((-(x ⬝ᵥ xStar) : ℝ) : EReal))
            simp_rw [sub_eq_add_neg]
            rw [Finset.sum_add_distrib]
            change ((A + B) + (C + D)) + E = (((A + C) + E) + (B + D))
            calc
              ((A + B) + (C + D)) + E = A + (B + (C + (D + E))) := by
                simp [add_assoc]
              _ = A + (C + (E + (B + D))) := by
                congr 1
                calc
                  B + (C + (D + E)) = B + C + (E + D) := by
                    rw [add_comm D E]
                    simp [add_assoc]
                  _ = B + (C + E) + D := by
                    have htmp : B + C + (E + D) = B + (C + E) + D := by
                      simp [add_assoc]
                    exact htmp
                  _ = (C + E + B) + D := by
                    rw [add_comm B (C + E)]
                  _ = C + (E + B) + D := by
                    have htmp : (C + E + B) + D = C + (E + B) + D := by
                      simp [add_assoc]
                    exact htmp
                  _ = C + (E + (B + D)) := by
                    simp [add_assoc]
              _ = (((A + C) + E) + (B + D)) := by
                simp [add_assoc]
    _ =
      (((x ⬝ᵥ
          (dualBalance data wStar - xStar) : ℝ) :
          EReal)) +
        (((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
            ERealConvex.fenchelConjugate data.h0 wStar.p0) +
          ∑ i : Fin m,
            ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                  ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
              ERealConvex.fenchelConjugate
                (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                (wStar.p i))) := by
            let K : EReal :=
              (((((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal)) -
                    ERealConvex.fenchelConjugate data.h0 wStar.p0) +
                  ∑ i : Fin m,
                    ((((data.α i * wStar.vStar i : ℝ) : EReal) +
                          ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
                      ERealConvex.fenchelConjugate
                        (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
                        (wStar.p i)))
            let L : EReal :=
              (((x ⬝ᵥ (data.a0Star + data.A0.transpose.mulVec wStar.p0) : ℝ) : EReal)) +
                ∑ i : Fin m,
                  (((x ⬝ᵥ
                      ((wStar.vStar i) • data.aStar i +
                          (data.A i).transpose.mulVec (wStar.p i)) : ℝ) : EReal)) +
                (((-(x ⬝ᵥ xStar) : ℝ) : EReal))
            have hL :
                L =
                  (((x ⬝ᵥ
                      (dualBalance data wStar - xStar) : ℝ) :
                      EReal)) := by
              simpa [L] using
                (translationLinearTerms_collect
                  (data := data) (x := x) (xStar := xStar) (wStar := wStar))
            simpa [L, K] using congrArg (fun t : EReal => t + K) hL
    _ =
      (((x ⬝ᵥ
          (dualBalance data wStar - xStar) : ℝ) :
          EReal)) +
        dualObjective data wStar := by
            rw [dualObjective]

/-- For closed proper convex program functions with full constraint effective domains and
nonnegative multipliers, the adjoint is the infimum over primal points of the explicit dual
objective plus the pairing with the balance residual. -/
lemma adjoint_eq_sInf_of_nonneg
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ)
    (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (hnonneg : ∀ i : Fin m, 0 ≤ wStar.vStar i) :
    adjoint data xStar wStar =
      sInf (Set.range fun x : Fin n → ℝ =>
        (((x ⬝ᵥ
            (dualBalance data wStar - xStar) : ℝ) : EReal)) +
          dualObjective data wStar) := by
  -- Rewrite the adjoint as an outer infimum over `x`, then collapse the inner parameter infimum
  -- at each primal point.
  rw [adjoint, sInf_range]
  have hCommute :
      (⨅ p : Parameter m n n0 ni × (Fin n → ℝ),
          bifunction data p.1 p.2 -
            (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing p.1 wStar : ℝ) : EReal))) =
        (⨅ p : (Fin n → ℝ) × Parameter m n n0 ni,
          bifunction data p.2 p.1 -
            (((p.1 ⬝ᵥ xStar : ℝ) : EReal)) +
            (((dualPairing p.2 wStar : ℝ) : EReal))) := by
    refine (Equiv.iInf_congr
      (Equiv.prodComm (Parameter m n n0 ni) (Fin n → ℝ)) ?_)
    intro p
    rfl
  calc
    (⨅ p : Parameter m n n0 ni × (Fin n → ℝ),
        bifunction data p.1 p.2 -
          (((p.2 ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing p.1 wStar : ℝ) : EReal))) =
      (⨅ p : (Fin n → ℝ) × Parameter m n n0 ni,
        bifunction data p.2 p.1 -
          (((p.1 ⬝ᵥ xStar : ℝ) : EReal)) +
          (((dualPairing p.2 wStar : ℝ) : EReal))) := hCommute
    _ =
      (⨅ x : Fin n → ℝ,
        ⨅ w : Parameter m n n0 ni,
          bifunction data w x - ((x ⬝ᵥ xStar : ℝ) : EReal) +
            ((dualPairing w wStar : ℝ) : EReal)) := iInf_prod
    _ =
      (⨅ x : Fin n → ℝ,
        (((x ⬝ᵥ
            (dualBalance data wStar - xStar) : ℝ) : EReal)) +
          dualObjective data wStar) := by
              refine iInf_congr ?_
              intro x
              exact iInf_parameter_eq_linear_add_dualObjective
                (data := data) (hh0 := hh0) (hh := hh) (hdom := hdom)
                (x := x) (xStar := xStar) (wStar := wStar) hnonneg
    _ =
      sInf (Set.range fun x : Fin n → ℝ =>
        (((x ⬝ᵥ
            (dualBalance data wStar - xStar) : ℝ) : EReal)) +
          dualObjective data wStar) := by
              rw [sInf_range]

/-- On the dual-feasible branch, the nonnegative adjoint rewrite
collapses to the explicit dual objective because the balance vector equals `x*`. -/
private lemma adjoint_eq_dualObjective_of_feasible
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ)
    {xStar : Fin n → ℝ} {wStar : DualParameter m n n0 ni}
    (hfeas : dualFeasible data xStar wStar) :
    adjoint data xStar wStar =
      dualObjective data wStar := by
  obtain ⟨hnonneg, hbalance⟩ := (dualFeasible_iff data xStar wStar).mp hfeas
  rw [adjoint_eq_sInf_of_nonneg
    (data := data) (hh0 := hh0) (hh := hh) (hdom := hdom)
    (xStar := xStar) (wStar := wStar) (hnonneg := hnonneg)]
  -- On the feasible branch the linear coefficient vanishes, so the ranged family is constant.
  simp [hbalance]

/-- On the nonnegative branch, if the balance vector does not equal
`x*`, then the free linear term has nonzero coefficient and the adjoint value is `-∞`. -/
private lemma adjoint_eq_bot_of_nonneg_of_balance_ne
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ)
    (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni)
    (hnonneg : ∀ i : Fin m, 0 ≤ wStar.vStar i)
    (hbalance_ne : dualBalance data wStar ≠ xStar) :
    adjoint data xStar wStar = (⊥ : EReal) := by
  have hMismatch :
      dualBalance data wStar - xStar ≠ 0 := by
    -- A zero difference would force the missing balance equality.
    intro hzero
    apply hbalance_ne
    exact sub_eq_zero.mp hzero
  -- Rewrite the adjoint by the nonnegative-branch formula and use the nonzero linear term to
  -- drive the infimum to `⊥`.
  rw [adjoint_eq_sInf_of_nonneg
    (data := data) (hh0 := hh0) (hh := hh) (hdom := hdom)
    (xStar := xStar) (wStar := wStar) (hnonneg := hnonneg)]
  let c := dualObjective data wStar
  have hc_top : c ≠ ⊤ := dualObjective_ne_top_of_nonneg data hh0 hh wStar hnonneg
  change sInf (Set.range fun x : Fin n → ℝ =>
    ((x ⬝ᵥ (dualBalance data wStar - xStar) : ℝ) : EReal) + c) = ⊥
  by_cases hc_bot : c = ⊥
  · rw [hc_bot, sInf_range]
    simp
  · rw [EReal.eq_bot_iff_forall_lt, sInf_range]
    intro r
    obtain ⟨x, hx⟩ :=
      exists_dotProduct_eq_of_ne_zero n (dualBalance data wStar - xStar)
        (r - c.toReal - 1) hMismatch
    refine (iInf_le _ x).trans_lt ?_
    rw [hx, ← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff,
      EReal.toReal_coe]
    linarith

/-- For closed proper convex head and constraint functions with full constraint
effective domains, the adjoint equals the explicit dual objective at feasible
covectors and negative infinity at infeasible covectors. -/
lemma adjoint_branches_of_fullDomain
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ) :
    ∀ xStar : Fin n → ℝ, ∀ wStar : DualParameter m n n0 ni,
      (dualFeasible data xStar wStar →
        adjoint data xStar wStar =
          dualObjective data wStar) ∧
      (¬ dualFeasible data xStar wStar →
        adjoint data xStar wStar = (⊥ : EReal)) := by
  intro xStar wStar
  constructor
  · -- The feasible branch is exactly the explicit adjoint formula on the nonnegative rewrite.
    intro hfeas
    exact adjoint_eq_dualObjective_of_feasible
      (data := data) (hh0 := hh0) (hh := hh) (hdom := hdom) hfeas
  · -- Infeasibility arises from a negative multiplier or a balance mismatch.
    intro hnotfeas
    rcases
        (not_dualFeasible_iff
          (data := data) (xStar := xStar) (wStar := wStar)).1 hnotfeas with
      hneg | ⟨hnonneg, hbalance_ne⟩
    · exact adjoint_eq_bot_of_exists_multiplier_neg data hh0 hh xStar wStar hneg
    · exact adjoint_eq_bot_of_nonneg_of_balance_ne
        (data := data) (hh0 := hh0) (hh := hh) (hdom := hdom)
        (xStar := xStar) (wStar := wStar) hnonneg hbalance_ne

/-- For an intermediate program with affine-represented, everywhere finite
closed proper convex constraints and a closed proper convex head, the adjoint
takes the explicit dual objective on the dual-feasible branch and negative
infinity elsewhere. The dual value is the supremum of that objective over
parameters feasible at the zero primal covector. -/
theorem adjointFormula_and_dualValue {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (hh0 : IsProperExtendedRealFunction data.h0 ∧
      ERealFunction.ClosedConvexFunction data.h0)
    (hh : ∀ i : Fin m, IsProperExtendedRealFunction (data.h i) ∧
      ERealFunction.ClosedConvexFunction (data.h i))
    (hdom : ∀ i : Fin m,
      effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ) :
    (∀ xStar : Fin n → ℝ, ∀ wStar : DualParameter m n n0 ni,
      (dualFeasible data xStar wStar → adjoint data xStar wStar = dualObjective data wStar) ∧
      (¬ dualFeasible data xStar wStar → adjoint data xStar wStar = (⊥ : EReal))) ∧
    dualValue data =
      sSup {v : EReal | ∃ wStar : DualParameter m n n0 ni,
        dualFeasible data (0 : Fin n → ℝ) wStar ∧ v = dualObjective data wStar} :=
  ⟨adjoint_branches_of_fullDomain data hh0 hh hdom, dualValue_eq_sSup data⟩

end IntermediateProgram
