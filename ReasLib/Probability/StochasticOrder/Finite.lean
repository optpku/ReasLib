/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Coupling
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Probability.Coupling.Finite
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Ordered couplings on finite partial orders

A row-stochastic kernel supported on pairs `a ≤ b` transports mass only upward.
The module uses convex separation for the compact set of attainable second
marginals to construct such a kernel from inequalities against increasing real
test functions.

For probability measures on a finite partially ordered space, lower-set mass
inequalities or Hall inequalities for upward neighborhoods yield a coupling
that gives mass one to ordered pairs.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] [PartialOrder α]

/-- `orderedRowKernelSet` is the raw ambient polytope of row-stochastic
kernels whose off-order entries vanish. -/
def orderedRowKernelSet : Set (α → α → ℝ) :=
  {K | (∀ a, K a ∈ standardSimplex ℝ α) ∧ ∀ a b, ¬ a ≤ b → K a b = 0}

/-- The attainable second marginals coming from ordered raw kernels. -/
def orderedSecondMarginalSet (p : α → ℝ) : Set (α → ℝ) :=
  Matrix.vecMul p '' orderedRowKernelSet (α := α)

/-- Membership in `orderedRowKernelSet` records row-simplex conditions
rowwise. -/
lemma mem_stdSimplex_of_mem_orderedRowKernelSet {K : α → α → ℝ}
    (hK : K ∈ orderedRowKernelSet (α := α)) (a : α) :
    K a ∈ standardSimplex ℝ α :=
  hK.1 a

/-- Membership in `orderedRowKernelSet` kills entries away from the order
relation. -/
lemma eq_zero_of_mem_orderedRowKernelSet {K : α → α → ℝ}
    (hK : K ∈ orderedRowKernelSet (α := α)) {a b : α} (hab : ¬ a ≤ b) :
    K a b = 0 :=
  hK.2 a b hab

/-- The raw ordered-kernel polytope is convex in ambient coordinates. -/
lemma convex_orderedRowKernelSet :
    Convex ℝ (orderedRowKernelSet (α := α)) := by
  intro K hK L hL s t hs ht hst
  refine ⟨?_, ?_⟩
  · -- Proof comment: each row stays in the simplex because the simplex is convex.
    intro a
    exact (convex_standardSimplex (𝕜 := ℝ) (ι := α)) (hK.1 a) (hL.1 a) hs ht hst
  · -- Proof comment: the off-order coordinates remain zero under convex combinations.
    intro a b hab
    simp [Pi.add_apply, Pi.smul_apply, hK.2 a b hab, hL.2 a b hab]

/-- The attainable second marginals form a convex set because they are
the linear image of the raw ordered-kernel polytope. -/
lemma convex_orderedSecondMarginalSet (p : α → ℝ) :
    Convex ℝ (orderedSecondMarginalSet (α := α) p) := by
  -- Proof comment: after fixing the ambient linear map, convexity is inherited from the source
  -- ordered-kernel polytope.
  let marginal : (α → α → ℝ) →ₗ[ℝ] (α → ℝ) := Matrix.vecMulBilin ℝ ℝ p
  change Convex ℝ (marginal '' orderedRowKernelSet)
  exact convex_orderedRowKernelSet.linear_image marginal

/-- The raw ordered-kernel polytope is closed in the ambient finite
coordinate space. -/
lemma orderedRowKernelSet_isClosed :
    IsClosed (orderedRowKernelSet (α := α)) := by
  classical
  let rowSet : Set (α → α → ℝ) := Set.pi Set.univ (fun _ : α ↦ standardSimplex ℝ α)
  have hRows : IsClosed rowSet := by
    exact isClosed_set_pi fun _ _ ↦ isClosed_standardSimplex ℝ α
  have hOff :
      IsClosed (⋂ a : α, ⋂ b : α, {K : α → α → ℝ | ¬ a ≤ b → K a b = 0}) := by
    refine isClosed_iInter fun a ↦ ?_
    refine isClosed_iInter fun b ↦ ?_
    by_cases hab : a ≤ b
    · -- Proof comment: ordered coordinates impose no constraint, so this slice is all of space.
      simp [hab]
    · -- Proof comment: off-order coordinates are cut out by one continuous evaluation equation.
      simpa [hab] using
        (isClosed_eq ((continuous_apply b).comp (continuous_apply a)) continuous_const)
  have hEq :
      orderedRowKernelSet (α := α) =
        rowSet ∩ ⋂ a : α, ⋂ b : α, {K : α → α → ℝ | ¬ a ≤ b → K a b = 0} := by
    ext K
    simp [orderedRowKernelSet, rowSet, Set.mem_pi]
  rw [hEq]
  exact hRows.inter hOff

/-- The raw ordered-kernel polytope is compact because each row lies in
the standard simplex and the off-order support equations are closed. -/
lemma orderedRowKernelSet_isCompact :
    IsCompact (orderedRowKernelSet (α := α)) := by
  let rowSet : Set (α → α → ℝ) := Set.pi Set.univ (fun _ : α ↦ standardSimplex ℝ α)
  have hRowsCompact : IsCompact rowSet := by
    simpa [rowSet] using isCompact_univ_pi (fun _ : α ↦ isCompact_standardSimplex ℝ α)
  have hSubset : orderedRowKernelSet (α := α) ⊆ rowSet := by
    intro K hK
    simpa [rowSet, Set.mem_pi] using hK.1
  exact IsCompact.of_isClosed_subset hRowsCompact
    (orderedRowKernelSet_isClosed (α := α)) hSubset

/-- The attainable ordered second marginals form a compact set because
they are the image of the compact raw kernel polytope under a linear map. -/
lemma orderedSecondMarginalSet_isCompact (p : α → ℝ) :
    IsCompact (orderedSecondMarginalSet (α := α) p) := by
  -- Proof comment: in the finite-dimensional ambient space every linear map is continuous, so the
  -- image of the compact source polytope is compact.
  let marginal : (α → α → ℝ) →ₗ[ℝ] (α → ℝ) := Matrix.vecMulBilin ℝ ℝ p
  change IsCompact (marginal '' orderedRowKernelSet)
  exact orderedRowKernelSet_isCompact.image marginal.continuous_of_finiteDimensional

/-- The deterministic kernel of a selector `σ` has entry `1` in column `σ a` of row `a`
and entry `0` in every other column. -/
def deterministicOrderedKernel (σ : α → α) : α → α → ℝ :=
  by
    classical
    exact fun a b ↦ if b = σ a then 1 else 0

/-- Deterministic ordered kernels lie in `orderedRowKernelSet` provided
the selector only moves points upward. -/
lemma deterministicOrderedKernel_mem_orderedRowKernelSet (σ : α → α)
    (hσ : ∀ a, a ≤ σ a) :
    deterministicOrderedKernel σ ∈ orderedRowKernelSet (α := α) := by
  classical
  refine ⟨?_, ?_⟩
  · -- Proof comment: each deterministic row is exactly a simplex vertex.
    intro a
    convert ite_eq_mem_standardSimplex ℝ (σ a) using 1
    funext b
    by_cases hb : b = σ a
    · simp [deterministicOrderedKernel, hb]
    · simp [deterministicOrderedKernel, hb, Ne.symm hb]
  · -- Proof comment: if `b` is not above `a`, then the deterministic selector cannot land at `b`.
    intro a b hab
    by_cases hEq : b = σ a
    · exact (hab (hEq ▸ hσ a)).elim
    · simp [deterministicOrderedKernel, hEq]

/-- On a finite partial order, if a nonnegative vector `q` dominates `p` against every
increasing real test function, then an order-supported row-stochastic kernel sends `p` to `q`
by the weighted second marginal map. -/
lemma exists_orderedRowKernel_of_monotoneLE
    (p q : α → ℝ)
    (hq_nonneg : ∀ b, 0 ≤ q b)
    (hMono : ∀ {g : α → ℝ}, Monotone g →
      ∑ a, p a * g a ≤ ∑ b, q b * g b) :
    ∃ K ∈ orderedRowKernelSet (α := α), Matrix.vecMul p K = q := by
  classical
  have hq_mem :
      q ∈ orderedSecondMarginalSet (α := α) p := by
    rw [← iInter_halfSpaces_eq
      (s := orderedSecondMarginalSet (α := α) p)
      (hs₁ := convex_orderedSecondMarginalSet (α := α) p)
      (hs₂ := (orderedSecondMarginalSet_isCompact (α := α) p).isClosed)]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro l
    let coeff : α → ℝ := fun b ↦ l (fun j ↦ if b = j then 1 else 0)
    let upperClosure : α → Finset α := fun a ↦ Finset.univ.filter fun b ↦ a ≤ b
    have hUpper_nonempty : ∀ a, (upperClosure a).Nonempty := by
      intro a
      exact ⟨a, by simp [upperClosure]⟩
    let σ : α → α := fun a ↦
      Classical.choose (Finset.exists_max_image (upperClosure a) coeff (hUpper_nonempty a))
    have hσ_mem : ∀ a, σ a ∈ upperClosure a := by
      intro a
      exact
        (Classical.choose_spec
          (Finset.exists_max_image (upperClosure a) coeff (hUpper_nonempty a))).1
    have hσ_max : ∀ a {c}, c ∈ upperClosure a → coeff c ≤ coeff (σ a) := by
      intro a c hc
      exact
        (Classical.choose_spec
          (Finset.exists_max_image (upperClosure a) coeff (hUpper_nonempty a))).2 c hc
    have hσ_mono : ∀ a, a ≤ σ a := by
      intro a
      exact (Finset.mem_filter.mp (hσ_mem a)).2
    let env : α → ℝ := fun a ↦ coeff (σ a)
    have hCoeff_le_env : ∀ b, coeff b ≤ env b := by
      intro b
      exact hσ_max b (by simp [upperClosure])
    have hEnv_antitone : Antitone env := by
      intro a b hab
      exact hσ_max a
        (by
          refine Finset.mem_filter.mpr ?_
          exact ⟨Finset.mem_univ _, le_trans hab (hσ_mono b)⟩)
    have hNegEnv_mono : Monotone fun a ↦ -env a := by
      intro a b hab
      exact neg_le_neg (hEnv_antitone hab)
    have hEnv_compare :
        ∑ b, q b * env b ≤ ∑ a, p a * env a := by
      -- Proof comment: apply the monotone test inequality to the increasing function `-env`.
      have hNeg :=
        hMono (g := fun a ↦ -env a) hNegEnv_mono
      have hNeg' : -(∑ a, p a * env a) ≤ -(∑ b, q b * env b) := by
        simpa [Finset.sum_neg_distrib, mul_comm, mul_left_comm, mul_assoc] using hNeg
      exact neg_le_neg_iff.mp hNeg'
    let K := deterministicOrderedKernel σ
    have hK : K ∈ orderedRowKernelSet (α := α) := by
      -- Proof comment: the selector `σ` always moves mass upward, so the deterministic kernel is
      -- supported on the order relation.
      exact deterministicOrderedKernel_mem_orderedRowKernelSet σ hσ_mono
    have hKernel_eval :
        l (Matrix.vecMul p K) = ∑ a, p a * env a := by
      -- Proof comment: expanding the linear functional in the standard basis turns the
      -- deterministic kernel into the chosen envelope values.
      calc
        l (Matrix.vecMul p K) =
            ∑ b, Matrix.vecMul p K b * coeff b := by
              simpa [coeff, smul_eq_mul] using
                l.toLinearMap.pi_apply_eq_sum_univ (Matrix.vecMul p K)
        _ = ∑ b, (∑ a, p a * K a b) * coeff b := by
              rfl
        _ = ∑ b, ∑ a, p a * (K a b * coeff b) := by
              refine Finset.sum_congr rfl ?_
              intro b hb
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro a ha
              ring
        _ = ∑ a, ∑ b, p a * (K a b * coeff b) := by
              rw [Finset.sum_comm]
        _ = ∑ a, p a * ∑ b, K a b * coeff b := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              rw [← Finset.mul_sum]
        _ = ∑ a, p a * env a := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              rw [Finset.sum_eq_single (σ a)]
              · simp [K, deterministicOrderedKernel, env]
              · intro b _ hb
                simp [K, deterministicOrderedKernel, hb]
              · simp
    have hq_eval :
        l q = ∑ b, q b * coeff b := by
      -- Proof comment: the same coordinate expansion computes the dual pairing with `q`.
      simpa [coeff, smul_eq_mul] using l.toLinearMap.pi_apply_eq_sum_univ q
    refine ⟨Matrix.vecMul p K, ⟨K, hK, rfl⟩, ?_⟩
    calc
      l q = ∑ b, q b * coeff b := hq_eval
      _ ≤ ∑ b, q b * env b := by
            refine Finset.sum_le_sum ?_
            intro b hb
            simpa [env, mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left (hCoeff_le_env b) (hq_nonneg b)
      _ ≤ ∑ a, p a * env a := hEnv_compare
      _ = l (Matrix.vecMul p K) := hKernel_eval.symm
  obtain ⟨K, hK, hMarginal⟩ := hq_mem
  exact ⟨K, hK, hMarginal⟩

end ProbabilityTheory

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Any finite amount of `ENNReal` mass dominated by a finite sum can be
extracted as a pointwise subweight supported on the same finite set. -/
private lemma existsSubweightLeFinsetSum {α : Type*} (s : Finset α)
    (w : α → ENNReal) (m : ENNReal) (hm : m ≤ Finset.sum s w) :
    ∃ v : α → ENNReal,
      (∀ a, v a ≤ w a) ∧
      (∀ a, a ∉ s → v a = 0) ∧
      Finset.sum s v = m := by
  classical
  revert m
  refine s.induction_on ?_ ?_
  · intro m hm
    have hm0 : m = 0 := by
      simpa using hm
    refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
    · -- Proof comment: on the empty support the only admissible subweight is zero.
      intro a
      simp
    · -- Proof comment: outside the empty set the subweight is zero by definition.
      intro a _
      simp
    · -- Proof comment: the empty sum is zero, matching the extracted mass.
      simp [hm0]
  · intro a s ha ih m hm
    by_cases hma : m ≤ w a
    · refine ⟨fun b ↦ if b = a then m else 0, ?_, ?_, ?_⟩
      · -- Proof comment: when the head weight already dominates `m`, place all mass at `a`.
        intro b
        by_cases hb : b = a
        · simp [hb, hma]
        · simp [hb]
      · -- Proof comment: every point outside `insert a s` still receives zero mass.
        intro b hb
        have hba : b ≠ a := by
          intro hba
          subst hba
          exact hb (by simp [ha])
        simp [hba]
      · -- Proof comment: the extracted support consists only of the inserted point `a`.
        simp [ha]
    · have hwa : w a ≤ m := le_of_not_ge hma
      have hwa_ne_top : w a ≠ ⊤ := by
        intro htop
        exact hma (htop ▸ le_top)
      have hrest : m - w a ≤ Finset.sum s w := by
        -- Proof comment: after peeling the full mass at `a`, the remaining target mass is still
        -- bounded by the remaining tail sum.
        have hm' : w a + (m - w a) ≤ Finset.sum (insert a s) w := by
          rw [add_comm, tsub_add_cancel_of_le hwa]
          simpa [Finset.sum_insert, ha, add_comm, add_left_comm, add_assoc] using hm
        simpa [Finset.sum_insert, ha, add_comm, add_left_comm, add_assoc] using
          (ENNReal.le_sub_of_add_le_left hwa_ne_top hm')
      rcases ih (m - w a) hrest with ⟨v, hv_le, hv_out, hv_sum⟩
      refine ⟨fun b ↦ if b = a then w a else v b, ?_, ?_, ?_⟩
      · -- Proof comment: keep the full original mass at `a` and use the inductive extractor on
        -- the remaining support.
        intro b
        by_cases hb : b = a
        · simp [hb]
        · simp [hb, hv_le b]
      · -- Proof comment: outside `insert a s`, both the new head mass and the tail extractor
        -- vanish.
        intro b hb
        by_cases hb' : b = a
        · subst hb'
          simp at hb
        · simp [hb', hv_out b (by simpa [hb'] using hb)]
      · -- Proof comment: the new sum is `w a` plus the inductively extracted remainder, which
        -- reconstructs `m`.
        calc
          Finset.sum (insert a s) (fun b ↦ if b = a then w a else v b)
              = w a + Finset.sum s v := by
                  rw [Finset.sum_insert ha]
                  rw [ite_eq_left rfl]
                  refine congrArg (fun t ↦ w a + t) ?_
                  refine Finset.sum_congr rfl ?_
                  intro b hb
                  have hba : b ≠ a := by
                    intro hba
                    subst hba
                    exact ha hb
                  simp [hba]
          _ = w a + (m - w a) := by rw [hv_sum]
          _ = m := by
              simpa [add_comm] using (tsub_add_cancel_of_le hwa)

/-- The raw finite extractor can be specialized to a principal upper
set without introducing any complement or normalization bookkeeping. -/
private lemma existsSubweightSupportedOnUpperClosure {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableRel (fun x y : α => x ≤ y)]
    (w : α → ENNReal) (a : α) (m : ENNReal)
    (hm : m ≤ Finset.sum (Finset.univ.filter fun b => a ≤ b) w) :
    ∃ v : α → ENNReal,
      (∀ b, v b ≤ w b) ∧
      (∀ b, ¬ a ≤ b → v b = 0) ∧
      Finset.sum Finset.univ v = m := by
  classical
  rcases existsSubweightLeFinsetSum (s := Finset.univ.filter fun b => a ≤ b) w m hm with
    ⟨v, hv_le, hv_out, hv_sum⟩
  refine ⟨v, hv_le, ?_, ?_⟩
  · -- Proof comment: the support condition is exactly membership in the filtered upper closure.
    intro b hb
    exact hv_out b (by simp [hb])
  · -- Proof comment: outside the principal upper set the extracted subweight is zero, so the sum
    -- over all points collapses to the filtered support sum.
    calc
      Finset.sum Finset.univ v = Finset.sum (Finset.univ.filter fun b => a ≤ b) v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro b _
        by_cases hb : a ≤ b
        · simp [hb]
        · simp [hb, hv_out b (by simp [hb])]
      _ = m := hv_sum

/-- A mass bounded by the total weight on a principal lower set can be realized by
a pointwise subweight supported on that lower set. -/
private lemma existsSubweightSupportedOnLowerClosure {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableRel (fun x y : α => x ≤ y)]
    (w : α → ENNReal) (b : α) (m : ENNReal)
    (hm : m ≤ Finset.sum (Finset.univ.filter fun a => a ≤ b) w) :
    ∃ v : α → ENNReal,
      (∀ a, v a ≤ w a) ∧
      (∀ a, ¬ a ≤ b → v a = 0) ∧
      Finset.sum Finset.univ v = m := by
  classical
  rcases existsSubweightLeFinsetSum (s := Finset.univ.filter fun a => a ≤ b) w m hm with
    ⟨v, hv_le, hv_out, hv_sum⟩
  refine ⟨v, hv_le, ?_, ?_⟩
  · -- Proof comment: the support condition is exactly membership in the filtered lower closure.
    intro a ha
    exact hv_out a (by simp [ha])
  · -- Proof comment: outside the principal lower closure the extracted subweight is zero, so the
    -- sum over the whole finite type collapses to the filtered support sum.
    calc
      Finset.sum Finset.univ v = Finset.sum (Finset.univ.filter fun a => a ≤ b) v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro a _
        by_cases ha : a ≤ b
        · simp [ha]
        · simp [ha, hv_out a (by simp [ha])]
      _ = m := hv_sum

/-- If `b` is minimal in the support of `q`, then the total `q`-mass on
its lower closure `Iic b` is already concentrated at `b`. -/
private lemma sum_lowerClosure_eq_of_support_minimal {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableRel (fun x y : α => x ≤ y)]
    (q : α → ENNReal) {b : α}
    (hmin : ∀ {a : α}, q a ≠ 0 → a ≤ b → a = b) :
    Finset.sum (Finset.univ.filter fun a => a ≤ b) q = q b := by
  classical
  have hb_mem : b ∈ Finset.univ.filter (fun a => a ≤ b) := by
    simp
  -- Proof comment: every other point in `Iic b` has zero `q`-mass by minimality of the support
  -- element `b`, so only the `b`-summand survives.
  refine Finset.sum_eq_single_of_mem b hb_mem ?_
  intro a ha hab
  by_cases haq : q a = 0
  · exact haq
  · exfalso
    exact hab (hmin haq (by simpa using (Finset.mem_filter.mp ha).2))

/-- On a finite partial order, the mass of a principal lower closure is
the finite sum of singleton masses over that lower closure. -/
private lemma measure_lowerClosure_eq_sum_singleton
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [PartialOrder α]
    [DecidableRel (fun x y : α => x ≤ y)]
    (μ : Measure α) (b : α) :
    μ {a | a ≤ b} =
      Finset.sum (Finset.univ.filter fun a => a ≤ b) (fun a ↦ μ {a}) := by
  classical
  calc
    μ {a | a ≤ b}
        = ∑ a : α, ({a | a ≤ b} : Set α).indicator (fun a ↦ μ {a}) a := by
            -- Proof comment: finite atomicity rewrites the lower-closure mass as a sum of
            -- singleton masses guarded by the lower-closure indicator.
            simpa using
              (Measure.tsum_indicator_apply_singleton
                (μ := μ) (s := {a | a ≤ b}) (Set.toFinite _).measurableSet).symm
    _ = Finset.sum (Finset.univ.filter fun a => a ≤ b) (fun a ↦ μ {a}) := by
          -- Proof comment: on the finite index type, the indicator sum is exactly the filtered
          -- sum over the principal lower closure.
          simpa [Set.indicator] using
            (Finset.sum_filter
              (s := Finset.univ)
              (f := fun a : α ↦ μ {a})
              (p := fun a ↦ a ≤ b)).symm

/-- A finite nonzero weight function on a partial order has a
support-minimal positive atom. -/
private lemma existsSupportMinimalPositiveMass
    {α : Type*} [Fintype α] [PartialOrder α]
    (q : α → ENNReal) (hq : ∃ a, q a ≠ 0) :
    ∃ b, q b ≠ 0 ∧ ∀ {a : α}, q a ≠ 0 → a ≤ b → a = b := by
  classical
  let s : Finset α := Finset.univ.filter fun a ↦ q a ≠ 0
  have hs_nonempty : s.Nonempty := by
    rcases hq with ⟨a, ha⟩
    exact ⟨a, by simp [s, ha]⟩
  rcases Finset.exists_minimal (s := s) hs_nonempty with ⟨b, hbmin⟩
  rcases (minimal_iff.mp hbmin) with ⟨hbmem, hbmin'⟩
  refine ⟨b, (Finset.mem_filter.mp hbmem).2, ?_⟩
  intro a ha hab
  -- Proof comment: minimality inside the positive support says any smaller positive atom must
  -- already coincide with `b`.
  exact (hbmin' (by simp [s, ha]) hab).symm

/-- A lower-set inequality lets us extract the whole mass of a
support-minimal target atom from the corresponding lower closure of the source singleton masses. -/
private lemma existsSubweightSupportedOnLowerClosure_of_lowerSetLE
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [PartialOrder α]
    [DecidableRel (fun x y : α => x ≤ y)]
    {ν1 ν2 : ProbabilityMeasure α}
    (hLower :
      ∀ D : Set α, IsLowerSet D → (ν2 : Measure α) D ≤ (ν1 : Measure α) D)
    {b : α}
    (hmin : ∀ {a : α}, (ν2 : Measure α) {a} ≠ 0 → a ≤ b → a = b) :
    ∃ v : α → ENNReal,
      (∀ a, v a ≤ (ν1 : Measure α) {a}) ∧
      (∀ a, ¬ a ≤ b → v a = 0) ∧
      Finset.sum Finset.univ v = (ν2 : Measure α) {b} := by
  classical
  have hLowerIic :
      (ν2 : Measure α) {a | a ≤ b} ≤ (ν1 : Measure α) {a | a ≤ b} := by
    -- Proof comment: the principal lower closure `Iic b` is itself a lower set.
    exact hLower {a | a ≤ b} (by
      intro x y hxy hyb
      exact le_trans hxy hyb)
  have hMass :
      (ν2 : Measure α) {b} ≤
        Finset.sum (Finset.univ.filter fun a => a ≤ b) (fun a ↦ (ν1 : Measure α) {a}) := by
    calc
      (ν2 : Measure α) {b}
          = Finset.sum (Finset.univ.filter fun a => a ≤ b) (fun a ↦ (ν2 : Measure α) {a}) := by
              -- Proof comment: support minimality collapses the target lower-closure mass to the
              -- single atom at `b`.
              symm
              exact sum_lowerClosure_eq_of_support_minimal
                (q := fun a ↦ (ν2 : Measure α) {a}) hmin
      _ = (ν2 : Measure α) {a | a ≤ b} := by
            -- Proof comment: rewrite the filtered singleton sum back as the lower-closure mass.
            exact (measure_lowerClosure_eq_sum_singleton (μ := (ν2 : Measure α)) b).symm
      _ ≤ (ν1 : Measure α) {a | a ≤ b} := hLowerIic
      _ = Finset.sum (Finset.univ.filter fun a => a ≤ b) (fun a ↦ (ν1 : Measure α) {a}) := by
            -- Proof comment: the source lower-closure mass has the same finite singleton
            -- expansion.
            exact measure_lowerClosure_eq_sum_singleton (μ := (ν1 : Measure α)) b
  -- Proof comment: apply the already-proved raw extractor on the lower closure with target mass
  -- equal to the singleton mass at the minimal atom `b`.
  exact existsSubweightSupportedOnLowerClosure
    (w := fun a ↦ (ν1 : Measure α) {a}) (b := b) (m := (ν2 : Measure α) {b}) hMass

/-- On a finite measurable space, the mass of a set is the sum of the
singleton masses over that set. -/
private lemma measure_apply_eq_sum_indicator_singleton
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) (s : Set α) :
    μ s = ∑ a : α, s.indicator (fun a ↦ μ {a}) a := by
  -- Proof comment: `Measure.tsum_indicator_apply_singleton` expands any countable atomic measure
  -- over the indicator of the target set, and the `Fintype` hypothesis turns the `tsum` into a
  -- finite sum.
  simpa using
    (Measure.tsum_indicator_apply_singleton
      (μ := μ) (s := s) (Set.toFinite s).measurableSet).symm

/-- On a finite measurable space, the singleton masses of a probability
measure sum to `1`. -/
private lemma sum_singletonMass_eq_one_finite
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure α) :
    (∑ a : α, (ν : Measure α) {a}) = 1 := by
  -- Proof comment: a finite probability measure is the sum of its singleton masses over the whole
  -- space, and the mass of the whole space is `1`.
  calc
    ∑ a : α, (ν : Measure α) {a} = (ν : Measure α) Set.univ := by
      symm
      simpa using
        (measure_apply_eq_sum_indicator_singleton
          (μ := (ν : Measure α)) (s := Set.univ))
    _ = 1 := by simp

/-- On a finite probability space, the real value of the mass of a set
is the sum of the real singleton masses over that set. -/
private lemma measure_apply_toReal_eq_sum_indicator_singleton_toReal
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure α) (s : Set α) :
    ((ν : Measure α) s).toReal =
      ∑ a : α, s.indicator (fun a ↦ ((ν : Measure α) {a}).toReal) a := by
  -- Proof comment: first expand the set mass into a finite sum of singleton masses in `ENNReal`,
  -- then convert that finite sum to `ℝ` termwise because every singleton mass is finite.
  rw [measure_apply_eq_sum_indicator_singleton (μ := (ν : Measure α)) (s := s)]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl ?_
    intro a ha
    by_cases hs : a ∈ s
    · simp [Set.indicator, hs]
    · simp [Set.indicator, hs]
  · intro a ha
    by_cases hs : a ∈ s
    · simpa [Set.indicator, hs] using
        (measure_ne_top (μ := (ν : Measure α)) ({a} : Set α))
    · simp [Set.indicator, hs]

/-- On a finite probability space, the real singleton masses also sum
to `1`. -/
private lemma sum_singletonMass_toReal_eq_one_finite
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure α) :
    (∑ a : α, ((ν : Measure α) {a}).toReal) = 1 := by
  -- Proof comment: convert the already-proved `ENNReal` normalization identity to `ℝ` termwise.
  calc
    ∑ a : α, ((ν : Measure α) {a}).toReal =
        (∑ a : α, (ν : Measure α) {a}).toReal := by
          symm
          exact ENNReal.toReal_sum fun a _ ↦
            (measure_ne_top (μ := (ν : Measure α)) ({a} : Set α))
    _ = 1 := by simp [sum_singletonMass_eq_one_finite (ν := ν)]

/-- Weighting an upper-set indicator by the real singleton masses of a
finite probability law recovers the real mass of that upper set times the indicator height. -/
private lemma sum_singletonMass_toReal_mul_indicator
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure α) (s : Set α) (c : ℝ) :
    ∑ a : α, ((ν : Measure α) {a}).toReal * s.indicator (fun _ ↦ c) a =
      ((ν : Measure α) s).toReal * c := by
  -- Proof comment: pull the constant height `c` out of the finite singleton-mass expansion of
  -- the set mass.
  calc
    ∑ a : α, ((ν : Measure α) {a}).toReal * s.indicator (fun _ ↦ c) a =
        ∑ a : α, s.indicator (fun a ↦ ((ν : Measure α) {a}).toReal) a * c := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          by_cases hs : a ∈ s
          · simp [Set.indicator, hs, mul_assoc, mul_left_comm, mul_comm]
          · simp [Set.indicator, hs]
    _ = (∑ a : α, s.indicator (fun a ↦ ((ν : Measure α) {a}).toReal) a) * c := by
          rw [Finset.sum_mul]
    _ = ((ν : Measure α) s).toReal * c := by
          rw [measure_apply_toReal_eq_sum_indicator_singleton_toReal (ν := ν) (s := s)]

/-- Upper-set mass inequalities already control the real weighted
expectations of upper-set indicators on a finite probability space. -/
private lemma upperSetIndicatorExpectationLE_finiteReal
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hUpper : ∀ U : Set α, IsUpperSet U → (ν1 : Measure α) U ≤ (ν2 : Measure α) U)
    (U : Set α) (hU : IsUpperSet U) {c : ℝ} (hc : 0 ≤ c) :
    ∑ a : α, ((ν1 : Measure α) {a}).toReal * U.indicator (fun _ ↦ c) a ≤
      ∑ a : α, ((ν2 : Measure α) {a}).toReal * U.indicator (fun _ ↦ c) a := by
  -- Proof comment: rewrite both finite sums as the corresponding upper-set masses times the
  -- common nonnegative height `c`, then use monotonicity of `toReal` on finite masses.
  calc
    ∑ a : α, ((ν1 : Measure α) {a}).toReal * U.indicator (fun _ ↦ c) a =
        ((ν1 : Measure α) U).toReal * c := by
          simpa using sum_singletonMass_toReal_mul_indicator (ν := ν1) (s := U) (c := c)
    _ ≤ ((ν2 : Measure α) U).toReal * c := by
          exact mul_le_mul_of_nonneg_right
            (ENNReal.toReal_mono
              (measure_ne_top (μ := (ν2 : Measure α)) U)
              (hUpper U hU))
            hc
    _ =
        ∑ a : α, ((ν2 : Measure α) {a}).toReal * U.indicator (fun _ ↦ c) a := by
          simpa using
            (sum_singletonMass_toReal_mul_indicator (ν := ν2) (s := U) (c := c)).symm

/-- On a finite partially ordered probability space, upper-set mass
inequalities imply the real expectation inequality for every monotone test function. -/
private lemma monotoneExpectationLE_of_upperSetLE_finiteReal
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hUpper : ∀ U : Set α, IsUpperSet U → (ν1 : Measure α) U ≤ (ν2 : Measure α) U)
    {g : α → ℝ} (hg_mono : Monotone g) :
    ∑ a : α, ((ν1 : Measure α) {a}).toReal * g a ≤
      ∑ a : α, ((ν2 : Measure α) {a}).toReal * g a := by
  classical
  obtain ⟨a⟩ := ν1.nonempty
  have hUniv : (Finset.univ : Finset α).Nonempty := ⟨a, Finset.mem_univ a⟩
  let m : ℝ := Finset.univ.inf' hUniv g
  let gShift : α → ℝ := fun a ↦ g a - m
  let M : ℝ := Finset.univ.sup' hUniv gShift
  have hgShift_nonneg : ∀ a : α, 0 ≤ gShift a := by
    intro a
    -- Proof comment: subtract the minimum value of `g` on the finite alphabet to enter the
    -- nonnegative layer-cake regime.
    exact sub_nonneg.mpr (Finset.inf'_le (s := Finset.univ) (f := g) (by simp))
  have hgShift_le : ∀ a : α, gShift a ≤ M := by
    intro a
    -- Proof comment: the shifted test is bounded above by its finite supremum on `Finset.univ`.
    exact Finset.le_sup' (s := Finset.univ) (f := gShift) (by simp)
  have hgShift_mono : Monotone gShift := by
    intro a b hab
    -- Proof comment: subtracting a constant preserves monotonicity.
    exact sub_le_sub_right (hg_mono hab) m
  let tail1 : ℝ → ℝ := fun t ↦ (ν1 : Measure α).real {a | t ≤ gShift a}
  let tail2 : ℝ → ℝ := fun t ↦ (ν2 : Measure α).real {a | t ≤ gShift a}
  have htail_meas1 : Measurable tail1 := by
    -- Proof comment: superlevel masses are antitone in the threshold parameter.
    apply Measurable.ennreal_toReal
    exact Antitone.measurable fun s t hst ↦
      measure_mono fun _ ha ↦ le_trans hst ha
  have htail_meas2 : Measurable tail2 := by
    -- Proof comment: the same antitone measurability holds for the second law.
    apply Measurable.ennreal_toReal
    exact Antitone.measurable fun s t hst ↦
      measure_mono fun _ ha ↦ le_trans hst ha
  have htail_int1 : IntegrableOn tail1 (Set.Ioc 0 M) := by
    -- Proof comment: every tail mass is bounded by the total mass `1`, so the finite interval
    -- integral is automatically integrable.
    apply Measure.integrableOn_of_bounded (M := (ν1 : Measure α).real Set.univ)
      measure_Ioc_lt_top.ne
    · exact htail_meas1.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t ↦ by
        simpa [tail1, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
          (measureReal_mono (Set.subset_univ {a : α | t ≤ gShift a})
            (measure_ne_top (μ := (ν1 : Measure α)) Set.univ))
  have htail_int2 : IntegrableOn tail2 (Set.Ioc 0 M) := by
    -- Proof comment: the same bounded-tail argument applies to the second law.
    apply Measure.integrableOn_of_bounded (M := (ν2 : Measure α).real Set.univ)
      measure_Ioc_lt_top.ne
    · exact htail_meas2.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t ↦ by
        simpa [tail2, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
          (measureReal_mono (Set.subset_univ {a : α | t ≤ gShift a})
            (measure_ne_top (μ := (ν2 : Measure α)) Set.univ))
  have htail_le :
      tail1 ≤ᵐ[volume.restrict (Set.Ioc 0 M)] tail2 := by
    -- Proof comment: every positive shifted superlevel set is an upper set, so `hUpper`
    -- compares the two tail masses pointwise on the integration interval.
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hUpperSet : IsUpperSet {a : α | t ≤ gShift a} := by
      intro a b hab ha
      exact le_trans ha (hgShift_mono hab)
    exact ENNReal.toReal_mono
      (measure_ne_top (μ := (ν2 : Measure α)) {a : α | t ≤ gShift a})
      (hUpper {a : α | t ≤ gShift a} hUpperSet)
  have hShift_integral :
      ∫ a, gShift a ∂(ν1 : Measure α) ≤ ∫ a, gShift a ∂(ν2 : Measure α) := by
    have hLayer1 :
        ∫ a, gShift a ∂(ν1 : Measure α) =
          ∫ t in Set.Ioc 0 M, tail1 t := by
      -- Proof comment: layer cake rewrites the shifted expectation as the integral of its
      -- superlevel masses over the finite range `[0, M]`.
      exact
        (Integrable.of_finite (μ := (ν1 : Measure α)) (f := gShift)).integral_eq_integral_Ioc_meas_le
          (Filter.Eventually.of_forall hgShift_nonneg)
          (Filter.Eventually.of_forall hgShift_le)
    have hLayer2 :
        ∫ a, gShift a ∂(ν2 : Measure α) =
          ∫ t in Set.Ioc 0 M, tail2 t := by
      -- Proof comment: the second law has the identical layer-cake representation.
      exact
        (Integrable.of_finite (μ := (ν2 : Measure α)) (f := gShift)).integral_eq_integral_Ioc_meas_le
          (Filter.Eventually.of_forall hgShift_nonneg)
          (Filter.Eventually.of_forall hgShift_le)
    rw [hLayer1, hLayer2]
    exact setIntegral_mono_ae_restrict htail_int1 htail_int2 htail_le
  have hShift_sum :
      ∑ a : α, ((ν1 : Measure α) {a}).toReal * gShift a ≤
        ∑ a : α, ((ν2 : Measure α) {a}).toReal * gShift a := by
    -- Proof comment: on a finite alphabet, the Bochner integrals are exactly the weighted
    -- singleton-mass sums from the target statement.
    rw [MeasureTheory.integral_fintype (μ := (ν1 : Measure α)) (f := gShift) Integrable.of_finite,
      MeasureTheory.integral_fintype (μ := (ν2 : Measure α)) (f := gShift) Integrable.of_finite]
      at hShift_integral
    simpa [Measure.real_def, smul_eq_mul] using hShift_integral
  have hDecomp1 :
      ∑ a : α, ((ν1 : Measure α) {a}).toReal * g a =
        m + ∑ a : α, ((ν1 : Measure α) {a}).toReal * gShift a := by
    -- Proof comment: add back the common minimum value using the normalization
    -- `∑_a ν₁ {a} = 1`.
    calc
      ∑ a : α, ((ν1 : Measure α) {a}).toReal * g a
          = ∑ a : α, (((ν1 : Measure α) {a}).toReal * m +
              ((ν1 : Measure α) {a}).toReal * gShift a) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              dsimp [gShift]
              ring
      _ = (∑ a : α, ((ν1 : Measure α) {a}).toReal * m) +
            ∑ a : α, ((ν1 : Measure α) {a}).toReal * gShift a := by
              rw [Finset.sum_add_distrib]
      _ = m + ∑ a : α, ((ν1 : Measure α) {a}).toReal * gShift a := by
            rw [show ∑ a : α, ((ν1 : Measure α) {a}).toReal * m =
                (∑ a : α, ((ν1 : Measure α) {a}).toReal) * m by
                  rw [Finset.sum_mul]]
            rw [sum_singletonMass_toReal_eq_one_finite (ν := ν1), one_mul]
  have hDecomp2 :
      ∑ a : α, ((ν2 : Measure α) {a}).toReal * g a =
        m + ∑ a : α, ((ν2 : Measure α) {a}).toReal * gShift a := by
    -- Proof comment: the same decomposition holds for `ν₂`, with the same minimum shift `m`.
    calc
      ∑ a : α, ((ν2 : Measure α) {a}).toReal * g a
          = ∑ a : α, (((ν2 : Measure α) {a}).toReal * m +
              ((ν2 : Measure α) {a}).toReal * gShift a) := by
              refine Finset.sum_congr rfl ?_
              intro a ha
              dsimp [gShift]
              ring
      _ = (∑ a : α, ((ν2 : Measure α) {a}).toReal * m) +
            ∑ a : α, ((ν2 : Measure α) {a}).toReal * gShift a := by
              rw [Finset.sum_add_distrib]
      _ = m + ∑ a : α, ((ν2 : Measure α) {a}).toReal * gShift a := by
            rw [show ∑ a : α, ((ν2 : Measure α) {a}).toReal * m =
                (∑ a : α, ((ν2 : Measure α) {a}).toReal) * m by
                  rw [Finset.sum_mul]]
            rw [sum_singletonMass_toReal_eq_one_finite (ν := ν2), one_mul]
  calc
    ∑ a : α, ((ν1 : Measure α) {a}).toReal * g a =
        m + ∑ a : α, ((ν1 : Measure α) {a}).toReal * gShift a := hDecomp1
    _ ≤ m + ∑ a : α, ((ν2 : Measure α) {a}).toReal * gShift a := by
          simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hShift_sum m
    _ = ∑ a : α, ((ν2 : Measure α) {a}).toReal * g a := hDecomp2.symm

/-- On a finite partial order, upper-set mass inequalities imply the
Hall neighborhood inequalities on finite subsets. -/
lemma hallCondition_of_upperSetLE_finite
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hUpper : ∀ U : Set α, IsUpperSet U → (ν1 : Measure α) U ≤ (ν2 : Measure α) U)
    (A : Finset α) :
    Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) ≤
      (ν2 : Measure α) {b | ∃ a ∈ A, a ≤ b} := by
  let U : Set α := {b | ∃ a ∈ A, a ≤ b}
  have hU_upper : IsUpperSet U := by
    -- Proof comment: the upward neighborhood of `A` stays upward by transitivity of the order.
    intro x y hxy hx
    rcases hx with ⟨a, haA, hax⟩
    exact ⟨a, haA, le_trans hax hxy⟩
  have hA_subset : (A : Set α) ⊆ U := by
    -- Proof comment: every element of `A` lies in its own upward neighborhood.
    intro a haA
    exact ⟨a, haA, le_rfl⟩
  have hLeft :
      Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) = (ν1 : Measure α) (A : Set α) := by
    -- Proof comment: finite atomicity rewrites the mass of `A` as the sum of its singleton masses.
    let p : PMF α := ((ν1 : Measure α)).toPMF
    have hp : p.toMeasure = (ν1 : Measure α) := by
      simpa [p] using (Measure.toPMF_toMeasure (μ := (ν1 : Measure α)))
    calc
      Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) = ∑ a ∈ A, p a := by
        simp [p, Measure.toPMF_apply]
      _ = p.toMeasure A := by
        symm
        simpa using (PMF.toMeasure_apply_finset (p := p) A)
      _ = (ν1 : Measure α) (A : Set α) := by
        rw [hp]
  calc
    Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) = (ν1 : Measure α) (A : Set α) := hLeft
    _ ≤ (ν1 : Measure α) U := measure_mono hA_subset
    _ ≤ (ν2 : Measure α) U := hUpper U hU_upper
    _ = (ν2 : Measure α) {b | ∃ a ∈ A, a ≤ b} := rfl

/-- A finite weight matrix with the prescribed marginal sums and zero weights off the
order relation defines a coupling with mass one on that relation. -/
private lemma existsOrderedCoupling_of_weightMatrix
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (m : α → α → ENNReal)
    (hMass : (∑ a : α, ∑ b : α, m a b) = 1)
    (hRows : ∀ a : α, (∑ b : α, m a b) = (ν1 : Measure α) {a})
    (hCols : ∀ b : α, (∑ a : α, m a b) = (ν2 : Measure α) {b})
    (hSupport : ∀ a b : α, ¬ a ≤ b → m a b = 0) :
    ∃ ψ : ProbabilityMeasure (α × α),
      IsCoupling ψ ν1 ν2 ∧
        (ψ : Measure (α × α)) {z | z.1 ≤ z.2} = 1 := by
  classical
  let p : PMF (α × α) := PMF.ofFintype
    (fun z : α × α ↦ m z.1 z.2) (by simpa [Fintype.sum_prod_type] using hMass)
  let ψ : ProbabilityMeasure (α × α) := ⟨p.toMeasure, inferInstance⟩
  refine ⟨ψ, ?_, ?_⟩
  · -- Proof comment: the finite singleton-mass characterization turns the row and column sum
    -- identities of `m` directly into the coupling equations.
    refine (isCoupling_iff_singletonMass_finite (ρ := ψ) (μ₁ := ν1) (μ₂ := ν2)).2 ?_
    constructor
    · intro a
      calc
        ∑ b : α, ((ψ : Measure (α × α)) {(a, b)}) = ∑ b : α, m a b := by
          simp [ψ, p]
        _ = (ν1 : Measure α) {a} := hRows a
    · intro b
      calc
        ∑ a : α, ((ψ : Measure (α × α)) {(a, b)}) = ∑ a : α, m a b := by
          simp [ψ, p]
        _ = (ν2 : Measure α) {b} := hCols b
  · have hSupportSubset :
        p.support ⊆ ({z : α × α | z.1 ≤ z.2} : Set (α × α)) := by
      -- Proof comment: a pair outside the order relation has zero matrix weight, so it cannot lie
      -- in the support of the PMF induced by `m`.
      intro z hz
      by_contra hzOrder
      have hzMass : m z.1 z.2 ≠ 0 := by
        have hz' : p z ≠ 0 := by
          simpa [PMF.support] using hz
        simpa [p] using hz'
      exact hzMass (hSupport z.1 z.2 hzOrder)
    -- Proof comment: for PMFs, support containment in a measurable set is equivalent to that set
    -- having probability `1`.
    change p.toMeasure ({z : α × α | z.1 ≤ z.2} : Set (α × α)) = 1
    exact
      (PMF.toMeasure_apply_eq_one_iff
        (p := p)
        (s := ({z : α × α | z.1 ≤ z.2} : Set (α × α)))
        (hs := (Set.toFinite _).measurableSet)).2 hSupportSubset

/-- An ordered row kernel that sends the first law's real singleton masses to the
second law's real singleton masses yields an ordered coupling. -/
private lemma existsOrderedCoupling_of_orderedRowKernel
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (K : α → α → ℝ)
    (hK : K ∈ orderedRowKernelSet (α := α))
    (hSecond :
      Matrix.vecMul (fun a ↦ ((ν1 : Measure α) {a}).toReal) K =
        fun b ↦ ((ν2 : Measure α) {b}).toReal) :
    ∃ ψ : ProbabilityMeasure (α × α),
      IsCoupling ψ ν1 ν2 ∧
        (ψ : Measure (α × α)) {z | z.1 ≤ z.2} = 1 := by
  classical
  let p : α → ℝ := fun a ↦ ((ν1 : Measure α) {a}).toReal
  let m : α → α → ENNReal := fun a b ↦ ENNReal.ofReal (p a * K a b)
  have hRow_nonneg : ∀ a b, 0 ≤ K a b := by
    intro a b
    exact (mem_stdSimplex_of_mem_orderedRowKernelSet (hK := hK) a).1 b
  have hRows :
      ∀ a : α, (∑ b : α, m a b) = (ν1 : Measure α) {a} := by
    intro a
    -- Proof comment: each row is the singleton mass `p a` times a simplex row, so the row sum
    -- recovers the first marginal atom exactly.
    calc
      ∑ b : α, m a b = ∑ b : α, ENNReal.ofReal (p a * K a b) := by
        rfl
      _ = ENNReal.ofReal (∑ b : α, p a * K a b) := by
            symm
            exact ENNReal.ofReal_sum_of_nonneg fun b _ ↦
              mul_nonneg (by simp [p]) (hRow_nonneg a b)
      _ = ENNReal.ofReal (p a * ∑ b : α, K a b) := by
            rw [Finset.mul_sum]
      _ = ENNReal.ofReal (p a) := by
            rw [(mem_stdSimplex_of_mem_orderedRowKernelSet (hK := hK) a).2, mul_one]
      _ = (ν1 : Measure α) {a} := by
            simp [p]
  have hCols :
      ∀ b : α, (∑ a : α, m a b) = (ν2 : Measure α) {b} := by
    intro b
    have hSecond_b :
        ∑ a : α, p a * K a b = ((ν2 : Measure α) {b}).toReal := by
      exact congrArg (fun f : α → ℝ ↦ f b) hSecond
    -- Proof comment: the prescribed real second marginal converts termwise to the target
    -- singleton mass because every summand is nonnegative.
    calc
      ∑ a : α, m a b = ∑ a : α, ENNReal.ofReal (p a * K a b) := by
        rfl
      _ = ENNReal.ofReal (∑ a : α, p a * K a b) := by
            symm
            exact ENNReal.ofReal_sum_of_nonneg fun a _ ↦
              mul_nonneg (by simp [p]) (hRow_nonneg a b)
      _ = ENNReal.ofReal (((ν2 : Measure α) {b}).toReal) := by rw [hSecond_b]
      _ = (ν2 : Measure α) {b} := by
            simp
  have hMass : (∑ a : α, ∑ b : α, m a b) = 1 := by
    -- Proof comment: summing the row identities reconstructs the full mass of `ν1`.
    calc
      ∑ a : α, ∑ b : α, m a b = ∑ a : α, (ν1 : Measure α) {a} := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        exact hRows a
      _ = 1 := sum_singletonMass_eq_one_finite (ν := ν1)
  have hSupport : ∀ a b : α, ¬ a ≤ b → m a b = 0 := by
    intro a b hab
    -- Proof comment: off the order relation the raw kernel already vanishes, so the packaged
    -- `ENNReal` matrix also vanishes.
    simp [m, eq_zero_of_mem_orderedRowKernelSet (hK := hK) hab]
  exact existsOrderedCoupling_of_weightMatrix
    (ν1 := ν1) (ν2 := ν2) m hMass hRows hCols hSupport

/-- On a finite partial order, Hall inequalities on singleton masses
imply the equivalent lower-set mass inequalities. -/
private lemma lowerSetLE_of_hallSingletonMass_finite
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hHall :
      ∀ A : Finset α,
        Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) ≤
          (ν2 : Measure α) {b | ∃ a ∈ A, a ≤ b}) :
    ∀ D : Set α, IsLowerSet D → (ν2 : Measure α) D ≤ (ν1 : Measure α) D := by
  classical
  intro D hD
  let A : Finset α := Finset.univ.filter fun a ↦ a ∉ D
  have hUpperClosure :
      {b : α | ∃ a ∈ A, a ≤ b} = Dᶜ := by
    -- Proof comment: the complement of a lower set is upper, so its upward closure is itself.
    ext b
    constructor
    · intro hb
      rcases hb with ⟨a, haA, hab⟩
      have ha_not_mem : a ∉ D := (Finset.mem_filter.mp haA).2
      intro hbD
      exact ha_not_mem (hD hab hbD)
    · intro hb
      exact ⟨b, by simpa [A] using hb, le_rfl⟩
  have hHallComp :
      (ν1 : Measure α) Dᶜ ≤ (ν2 : Measure α) Dᶜ := by
    -- Proof comment: apply Hall to the finite complement of `D` and rewrite both sides using the
    -- atomic decomposition of finite probability measures.
    calc
      (ν1 : Measure α) Dᶜ
          = ∑ a : α, (Dᶜ).indicator (fun a ↦ (ν1 : Measure α) {a}) a := by
              rw [measure_apply_eq_sum_indicator_singleton (μ := (ν1 : Measure α)) (s := Dᶜ)]
      _ = Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) := by
          simpa [A, Set.indicator] using
            (Finset.sum_filter
              (s := Finset.univ)
              (f := fun a : α ↦ (ν1 : Measure α) {a})
              (p := fun a ↦ a ∉ D)).symm
      _ ≤ (ν2 : Measure α) {b | ∃ a ∈ A, a ≤ b} := hHall A
      _ = (ν2 : Measure α) Dᶜ := by rw [hUpperClosure]
  have hD_meas : MeasurableSet D := (Set.toFinite D).measurableSet
  have hD_compl_meas : MeasurableSet Dᶜ := hD_meas.compl
  -- Proof comment: complement probabilities sum to `1`, so the complement inequality reverses to
  -- the desired lower-set inequality.
  calc
    (ν2 : Measure α) D = 1 - (ν2 : Measure α) Dᶜ := by
      simpa [compl_compl] using
        (MeasureTheory.prob_compl_eq_one_sub (μ := (ν2 : Measure α)) (s := Dᶜ) hD_compl_meas)
    _ ≤ 1 - (ν1 : Measure α) Dᶜ := tsub_le_tsub_left hHallComp 1
    _ = (ν1 : Measure α) D := by
      simpa [compl_compl] using
        (MeasureTheory.prob_compl_eq_one_sub (μ := (ν1 : Measure α)) (s := Dᶜ) hD_compl_meas).symm

/-- Lower-set inequalities are equivalent, by complement, to the
corresponding upper-set inequalities on a finite probability space. -/
private lemma upperSetLE_of_lowerSetLE_finite
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hLower :
      ∀ D : Set α, IsLowerSet D → (ν2 : Measure α) D ≤ (ν1 : Measure α) D) :
    ∀ U : Set α, IsUpperSet U → (ν1 : Measure α) U ≤ (ν2 : Measure α) U := by
  intro U hU
  have hLowerCompl :
      (ν2 : Measure α) Uᶜ ≤ (ν1 : Measure α) Uᶜ := by
    -- Proof comment: the complement of an upper set is lower, so the given hypothesis applies
    -- directly after swapping to complements.
    exact hLower Uᶜ fun x y hxy hyU ↦ by
      intro hxU
      exact hyU (hU hxy hxU)
  have hU_meas : MeasurableSet U := (Set.toFinite U).measurableSet
  have hU_compl_meas : MeasurableSet Uᶜ := hU_meas.compl
  -- Proof comment: complement probabilities sum to `1`, so the lower-set inequality on `Uᶜ`
  -- reverses to the desired upper-set inequality on `U`.
  calc
    (ν1 : Measure α) U = 1 - (ν1 : Measure α) Uᶜ := by
      simpa [compl_compl] using
        (MeasureTheory.prob_compl_eq_one_sub (μ := (ν1 : Measure α)) (s := Uᶜ) hU_compl_meas)
    _ ≤ 1 - (ν2 : Measure α) Uᶜ := tsub_le_tsub_left hLowerCompl 1
    _ = (ν2 : Measure α) U := by
      simpa [compl_compl] using
        (MeasureTheory.prob_compl_eq_one_sub (μ := (ν2 : Measure α)) (s := Uᶜ) hU_compl_meas).symm

/-- Either a proper nonempty lower set is already tight, or every
proper nonempty lower set is strictly slack. -/
private lemma properTightLowerSet_or_allProperLowerSetsStrict
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hLower :
      ∀ D : Set α, IsLowerSet D → (ν2 : Measure α) D ≤ (ν1 : Measure α) D) :
    (∃ D : Set α,
        IsLowerSet D ∧ D.Nonempty ∧ D ≠ Set.univ ∧
          (ν2 : Measure α) D = (ν1 : Measure α) D) ∨
      ∀ D : Set α, IsLowerSet D → D.Nonempty → D ≠ Set.univ →
        (ν2 : Measure α) D < (ν1 : Measure α) D := by
  classical
  by_cases hTight :
      ∃ D : Set α,
        IsLowerSet D ∧ D.Nonempty ∧ D ≠ Set.univ ∧
          (ν2 : Measure α) D = (ν1 : Measure α) D
  · exact Or.inl hTight
  · refine Or.inr ?_
    intro D hD hDne hDproper
    have hle : (ν2 : Measure α) D ≤ (ν1 : Measure α) D := hLower D hD
    have hne :
        (ν2 : Measure α) D ≠ (ν1 : Measure α) D := by
      intro hEq
      exact hTight ⟨D, hD, hDne, hDproper, hEq⟩
    exact lt_of_le_of_ne hle hne

/-- Every coupling spends at least the lower-set mass gap on the
off-order region. -/
private lemma lowerSetGap_le_offOrderMass_of_isCoupling
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    {ψ : ProbabilityMeasure (α × α)}
    (hCoupling : IsCoupling ψ ν1 ν2)
    (D : Set α) (hD : IsLowerSet D) :
    (ν2 : Measure α) D ≤
      (ν1 : Measure α) D +
        (ψ : Measure (α × α)) {z | ¬ z.1 ≤ z.2} := by
  classical
  rcases (isCoupling_iff ψ ν1 ν2).1 hCoupling with ⟨hfst, hsnd⟩
  let B : Set (α × α) := {z | z.2 ∈ D}
  let A : Set (α × α) := {z | z.1 ∈ D}
  let Bad : Set (α × α) := {z | z.1 ∉ D ∧ z.2 ∈ D}
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hBad_meas : MeasurableSet Bad := (Set.toFinite Bad).measurableSet
  have hA_union :
      B ⊆ A ∪ Bad := by
    intro z hz
    by_cases hzA : z.1 ∈ D
    · exact Or.inl hzA
    · exact Or.inr ⟨hzA, hz⟩
  have hBad_subset :
      Bad ⊆ ({z : α × α | ¬ z.1 ≤ z.2} : Set (α × α)) := by
    intro z hz
    rcases hz with ⟨hzNotD, hzD⟩
    intro hzle
    exact hzNotD (hD hzle hzD)
  have hfst_apply :
      (ν1 : Measure α) D = (ψ : Measure (α × α)) A := by
    -- Proof comment: rewrite the first marginal mass as the mass of the first-coordinate fiber.
    have hEq :
        Measure.map Prod.fst (ψ : Measure (α × α)) = (ν1 : Measure α) := by
      exact congrArg (fun ρ : ProbabilityMeasure α ↦ (ρ : Measure α)) hfst
    calc
      (ν1 : Measure α) D = Measure.map Prod.fst (ψ : Measure (α × α)) D := by rw [hEq.symm]
      _ = (ψ : Measure (α × α)) A := by
            rw [Measure.map_apply measurable_fst (Set.toFinite D).measurableSet]
            rfl
  have hsnd_apply :
      (ν2 : Measure α) D = (ψ : Measure (α × α)) B := by
    -- Proof comment: the same rewriting identifies the second marginal with the second-coordinate
    -- fiber over `D`.
    have hEq :
        Measure.map Prod.snd (ψ : Measure (α × α)) = (ν2 : Measure α) := by
      exact congrArg (fun ρ : ProbabilityMeasure α ↦ (ρ : Measure α)) hsnd
    calc
      (ν2 : Measure α) D = Measure.map Prod.snd (ψ : Measure (α × α)) D := by rw [hEq.symm]
      _ = (ψ : Measure (α × α)) B := by
            rw [Measure.map_apply measurable_snd (Set.toFinite D).measurableSet]
            rfl
  -- Proof comment: any point with second coordinate in `D` either already has first coordinate in
  -- `D`, or it contributes to the bad off-order region.
  calc
    (ν2 : Measure α) D = (ψ : Measure (α × α)) B := hsnd_apply
    _ ≤ (ψ : Measure (α × α)) A + (ψ : Measure (α × α)) Bad := by
          exact le_trans (measure_mono hA_union) (measure_union_le _ _)
    _ ≤ (ψ : Measure (α × α)) A +
          (ψ : Measure (α × α)) ({z : α × α | ¬ z.1 ≤ z.2} : Set (α × α)) := by
            exact add_le_add le_rfl (measure_mono hBad_subset)
    _ = (ν1 : Measure α) D +
          (ψ : Measure (α × α)) ({z : α × α | ¬ z.1 ≤ z.2} : Set (α × α)) := by
            rw [hfst_apply]

/-- If every lower set has at most as much mass under `ν2` as under `ν1`,
there is a coupling of the two finite laws that gives mass one to ordered pairs. -/
lemma existsOrderedCoupling_finite_of_lowerSetLE
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hLower :
      ∀ D : Set α, IsLowerSet D → (ν2 : Measure α) D ≤ (ν1 : Measure α) D) :
    ∃ ψ : ProbabilityMeasure (α × α),
      IsCoupling ψ ν1 ν2 ∧
        (ψ : Measure (α × α)) {z | z.1 ≤ z.2} = 1 := by
  classical
  have hUpper :
      ∀ U : Set α, IsUpperSet U → (ν1 : Measure α) U ≤ (ν2 : Measure α) U :=
    upperSetLE_of_lowerSetLE_finite (ν1 := ν1) (ν2 := ν2) hLower
  have hMonotoneReal :
      ∀ {g : α → ℝ}, Monotone g →
        ∑ a : α, ((ν1 : Measure α) {a}).toReal * g a ≤
          ∑ a : α, ((ν2 : Measure α) {a}).toReal * g a := by
    -- Upper-set indicators control every monotone real test via its superlevel sets.
    intro g hg
    exact monotoneExpectationLE_of_upperSetLE_finiteReal
      (ν1 := ν1) (ν2 := ν2) hUpper hg
  let p : α → ℝ := fun a ↦ ((ν1 : Measure α) {a}).toReal
  let q : α → ℝ := fun b ↦ ((ν2 : Measure α) {b}).toReal
  have hq_nonneg : ∀ b, 0 ≤ q b := by
    intro b
    simp [q]
  have hMonotoneKernel :
      ∀ {g : α → ℝ}, Monotone g →
        ∑ a : α, p a * g a ≤ ∑ b : α, q b * g b := by
    intro g hg
    -- Express each expectation using its singleton weights.
    simpa [p, q] using hMonotoneReal (g := g) hg
  -- Realize the monotone test inequalities by an ordered row kernel.
  obtain ⟨K, hK, hSecond⟩ :=
    exists_orderedRowKernel_of_monotoneLE (α := α) p q hq_nonneg
      (by
        intro g hg
        exact hMonotoneKernel hg)
  -- The ordered kernel induces a coupling by weighting its rows by the first marginal.
  exact existsOrderedCoupling_of_orderedRowKernel
    (ν1 := ν1) (ν2 := ν2) K hK (by simpa [p, q] using hSecond)

/-- If the `ν1` singleton masses on every finite subset sum to at most the
`ν2` mass of its upward neighborhood, there is a coupling of the two laws with mass one
on the order relation. -/
lemma existsOrderedCoupling_finite_of_hall
    {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [PartialOrder α]
    {ν1 ν2 : ProbabilityMeasure α}
    (hHall :
      ∀ A : Finset α,
        Finset.sum A (fun a ↦ (ν1 : Measure α) {a}) ≤
          (ν2 : Measure α) {b | ∃ a ∈ A, a ≤ b}) :
    ∃ ψ : ProbabilityMeasure (α × α),
      IsCoupling ψ ν1 ν2 ∧
        (ψ : Measure (α × α)) {z | z.1 ≤ z.2} = 1 := by
  classical
  have hLower :
      ∀ D : Set α, IsLowerSet D → (ν2 : Measure α) D ≤ (ν1 : Measure α) D :=
    lowerSetLE_of_hallSingletonMass_finite (ν1 := ν1) (ν2 := ν2) hHall
  -- Proof comment: the Hall inequalities are now normalized to the lower-set formulation that
  -- matches the compiled finite lower-closure API.
  exact existsOrderedCoupling_finite_of_lowerSetLE (ν1 := ν1) (ν2 := ν2) hLower

end ProbabilityTheory
