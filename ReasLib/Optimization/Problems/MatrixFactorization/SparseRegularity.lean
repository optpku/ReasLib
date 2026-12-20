/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Coordinates
public import ReasLib.Optimization.Problems.MatrixFactorization.Sparse
import ReasLib.InformationTheory.Sparsity
import ReasLib.Optimization.Problems.MatrixFactorization.Polynomial
import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Piecewise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Regularity of sparse nonnegative matrix factorization

The constrained objective limits the number of nonzero entries in each factor,
and the penalized objective charges for them. Both enforce nonnegativity.
On each fixed support, the finite part of either objective is the polynomial
Frobenius loss plus a constant. With nonnegative budgets or positive penalty
weights, respectively, the objectives are semialgebraic, proper, and lower
semicontinuous, yielding the Kurdyka–Łojasiewicz property in factor coordinates.
-/

public section

open MvPolynomial Filter
open scoped Topology

section SparseValues

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The two Hamming counts in a sum-indexed coordinate space. -/
private noncomputable def blockCounts (x : α ⊕ β → ℝ) : ℕ × ℕ :=
  (hammingNorm (x ∘ Sum.inl), hammingNorm (x ∘ Sum.inr))

/-- A sparse objective with a real loss, a count-dependent penalty
and an admissible set of count pairs, restricted to nonnegative coordinates. -/
private noncomputable def sparseValue (loss : (α ⊕ β → ℝ) → ℝ) (penalty : ℕ × ℕ → ℝ)
    (allowed : Set (ℕ × ℕ)) (x : α ⊕ β → ℝ) : WithTop ℝ :=
  ↑(penalty (blockCounts x) + loss x) +
    ({y | (∀ i, 0 ≤ y i) ∧ blockCounts y ∈ allowed} : Set (α ⊕ β → ℝ)).indicatorTop x

/-- A sparse objective is finite exactly on the nonnegative cone
with admissible counts, where its value is the sum of penalty and loss. -/
private lemma sparseValue_eq_coe_iff (loss : (α ⊕ β → ℝ) → ℝ) (penalty : ℕ × ℕ → ℝ)
    (allowed : Set (ℕ × ℕ)) (x : α ⊕ β → ℝ) (r : ℝ) :
    sparseValue loss penalty allowed x = (r : WithTop ℝ) ↔
      ((∀ i, 0 ≤ x i) ∧ blockCounts x ∈ allowed) ∧ r = penalty (blockCounts x) + loss x := by
  -- Split on the set defining the indicator; its outside branch has no real graph point.
  let S : Set (α ⊕ β → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ blockCounts y ∈ allowed}
  change ↑(penalty (blockCounts x) + loss x) + S.indicatorTop x = (r : WithTop ℝ) ↔
    x ∈ S ∧ r = penalty (blockCounts x) + loss x
  by_cases hx : x ∈ S
  · simp only [S.indicatorTop_of_mem x hx, add_zero, WithTop.coe_eq_coe, hx, true_and, eq_comm]
  · simp only [S.indicatorTop_of_notMem x hx, WithTop.add_top, WithTop.top_ne_coe, hx, false_and]

omit [Fintype α] [Fintype β] in
/-- On a nonnegative coordinate piece, the positive-coordinate
tests specify both nonnegativity and the two exact zero patterns. -/
private lemma positiveBlockPattern_iff [DecidableEq (α ⊕ β)]
    (x : α ⊕ β → ℝ) (zeros : Finset α × Finset β) :
    (∀ i, if i ∈ zeros.1.disjSum zeros.2 then x i = 0 else 0 < eval x (X i)) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, x (Sum.inl i) = 0 ↔ i ∈ zeros.1) ∧
        (∀ j, x (Sum.inr j) = 0 ↔ j ∈ zeros.2) := by
  -- A coordinate in a zero set is zero; every other coordinate is strictly positive.
  have hcoord (i : α ⊕ β) : (if i ∈ zeros.1.disjSum zeros.2 then x i = 0 else 0 < x i) ↔
      0 ≤ x i ∧ (x i = 0 ↔ i ∈ zeros.1.disjSum zeros.2) := by
    by_cases hi : i ∈ zeros.1.disjSum zeros.2
    · simp only [hi, ite_true, iff_true]
      exact ⟨fun hx ↦ ⟨hx.ge, hx⟩, And.right⟩
    · simp only [hi, ite_false, iff_false]
      exact ⟨fun hx ↦ ⟨hx.le, hx.ne'⟩, fun ⟨hn, hz⟩ ↦ lt_of_le_of_ne hn (Ne.symm hz)⟩
  simp only [eval_X, hcoord, forall_and, Sum.forall, Finset.inl_mem_disjSum,
    Finset.inr_mem_disjSum]

/-- A polynomial loss and arbitrary real penalties indexed by
the two Hamming counts give a semialgebraic sparse objective. -/
private lemma isSemialgebraicSparseValue (L : MvPolynomial (α ⊕ β) ℝ)
    (penalty : ℕ × ℕ → ℝ) (allowed : Set (ℕ × ℕ)) :
    Function.isSemialgebraic (sparseValue (fun x ↦ eval x L) penalty allowed) := by
  classical
  -- Retain only the zero patterns whose constant count pairs meet the count constraints.
  let counts (zeros : Finset α × Finset β) : ℕ × ℕ :=
    (Fintype.card α - zeros.1.card, Fintype.card β - zeros.2.card)
  let P := {zeros : Finset α × Finset β // counts zeros ∈ allowed}
  refine Function.isSemialgebraic_of_zeroPatterns (P := P) (fun z ↦ z.1.1.disjSum z.1.2) X
    (fun z ↦ C (penalty (counts z.1)) + L) ?_
  intro x r
  simp only [sparseValue_eq_coe_iff, positiveBlockPattern_iff, map_add, eval_C]
  -- Exact zero patterns determine the actual pair of counts, in both directions.
  have hcounts (z : Finset α × Finset β)
      (hleft : ∀ i, x (Sum.inl i) = 0 ↔ i ∈ z.1)
      (hright : ∀ i, x (Sum.inr i) = 0 ↔ i ∈ z.2) : blockCounts x = counts z := by
    unfold blockCounts counts
    rw [hammingNorm_eq_card_sub_card_zeros (x ∘ Sum.inl) z.1 hleft,
      hammingNorm_eq_card_sub_card_zeros (x ∘ Sum.inr) z.2 hright]
  constructor
  · rintro ⟨⟨hn, ha⟩, hr⟩
    let z : Finset α × Finset β := (Finset.univ.filter (fun i ↦ x (Sum.inl i) = 0),
      Finset.univ.filter (fun i ↦ x (Sum.inr i) = 0))
    have hleft : ∀ i, x (Sum.inl i) = 0 ↔ i ∈ z.1 := by
      simp only [z, Finset.mem_filter, Finset.mem_univ, true_and, implies_true]
    have hright : ∀ i, x (Sum.inr i) = 0 ↔ i ∈ z.2 := by
      simp only [z, Finset.mem_filter, Finset.mem_univ, true_and, implies_true]
    rw [hcounts z hleft hright] at ha hr
    exact ⟨⟨z, ha⟩, ⟨hn, hleft, hright⟩, hr⟩
  · rintro ⟨z, ⟨hn, hleft, hright⟩, hr⟩
    rw [hcounts z.1 hleft hright]
    exact ⟨⟨hn, z.2⟩, hr⟩

end SparseValues

namespace NMF

section FactorCoordinates

variable {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]

/-- In factor coordinates, the Frobenius loss is a polynomial. -/
private lemma existsLossPolynomial (data : Matrix m n ℝ) :
    ∃ L : MvPolynomial ((m × r) ⊕ (r × n)) ℝ, ∀ x,
      eval x L = loss data (factorEquiv x).1 (factorEquiv x).2 := by
  refine ⟨lossPolynomial data, fun x ↦ ?_⟩
  have hpack : Sum.elim (fun ij : m × r ↦ (factorEquiv x).1 ij.1 ij.2)
      (fun ij : r × n ↦ (factorEquiv x).2 ij.1 ij.2) = x := by
    funext index
    cases index with
    | inl ij => exact factorEquiv_fst_apply x ij.1 ij.2
    | inr ij => exact factorEquiv_snd_apply x ij.1 ij.2
  rw [← lossPolynomial_eval, hpack]

/-- In factor coordinates, feasibility is a nonnegative coordinate
test and a pair of Hamming budget bounds. -/
private lemma constrainedInCoordinates (data : Matrix m n ℝ) (left right : ℝ) :
    (fun x : (m × r) ⊕ (r × n) → ℝ ↦ constrainedObjective data left right (factorEquiv x)) =
      sparseValue (fun x ↦ loss data (factorEquiv x).1 (factorEquiv x).2) (fun _ ↦ 0)
        {c | (c.1 : ℝ) ≤ left ∧ (c.2 : ℝ) ≤ right} := by
  funext x
  rw [show factorEquiv x = ((factorEquiv x).1, (factorEquiv x).2) from (Prod.eta _).symm,
    constrainedObjective_apply]
  -- Each factor indicator checks the sign and count of one coordinate block.
  let A : Set (Matrix m r ℝ) := (Set.Ici (0 : ℝ)).matrix ∩
    {a | (hammingNorm (fun p : m × r ↦ a p.1 p.2) : ℝ) ≤ left}
  let B : Set (Matrix r n ℝ) := (Set.Ici (0 : ℝ)).matrix ∩
    {b | (hammingNorm (fun p : r × n ↦ b p.1 p.2) : ℝ) ≤ right}
  let S : Set (((m × r) ⊕ (r × n)) → ℝ) := {y | (∀ i, 0 ≤ y i) ∧
    ((blockCounts y).1 : ℝ) ≤ left ∧ ((blockCounts y).2 : ℝ) ≤ right}
  have hS : x ∈ S ↔ (factorEquiv x).1 ∈ A ∧ (factorEquiv x).2 ∈ B := by
    simp only [S, A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_matrix, Set.mem_Ici,
      blockCounts, factorEquiv_fst_apply, factorEquiv_snd_apply,
      Sum.forall, Prod.forall]
    exact ⟨fun ⟨⟨ha, hb⟩, hc, hd⟩ ↦ ⟨⟨ha, hc⟩, hb, hd⟩,
      fun ⟨⟨ha, hc⟩, hb, hd⟩ ↦ ⟨⟨ha, hb⟩, hc, hd⟩⟩
  change A.indicatorTop (factorEquiv x).1 + B.indicatorTop (factorEquiv x).2 +
      ↑(loss data (factorEquiv x).1 (factorEquiv x).2) =
    ↑(0 + loss data (factorEquiv x).1 (factorEquiv x).2) + S.indicatorTop x
  by_cases ha : (factorEquiv x).1 ∈ A <;> by_cases hb : (factorEquiv x).2 ∈ B <;>
    simp [hS, ha, hb, Set.indicatorTop_of_mem, Set.indicatorTop_of_notMem]

/-- In factor coordinates, the penalized objective restricts a
weighted sum of counts and the loss to the nonnegative cone. -/
private lemma penalizedInCoordinates (data : Matrix m n ℝ) (left right : ℝ) :
    (fun x : (m × r) ⊕ (r × n) → ℝ ↦ penalizedObjective data left right (factorEquiv x)) =
      sparseValue (fun x ↦ loss data (factorEquiv x).1 (factorEquiv x).2)
        (fun c ↦ left * c.1 + right * c.2) Set.univ := by
  funext x
  rw [show factorEquiv x = ((factorEquiv x).1, (factorEquiv x).2) from (Prod.eta _).symm,
    penalizedObjective_apply]
  -- The sign tests on both factors are equivalent to the single cone test on the sum.
  let A : Set (Matrix m r ℝ) := (Set.Ici (0 : ℝ)).matrix
  let B : Set (Matrix r n ℝ) := (Set.Ici (0 : ℝ)).matrix
  let S : Set (((m × r) ⊕ (r × n)) → ℝ) := {y | (∀ i, 0 ≤ y i) ∧
    blockCounts y ∈ Set.univ}
  have hS : x ∈ S ↔ (factorEquiv x).1 ∈ A ∧ (factorEquiv x).2 ∈ B := by
    simp only [S, A, B, Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_matrix,
      Set.mem_Ici, factorEquiv_fst_apply, factorEquiv_snd_apply, Sum.forall, Prod.forall]
  let value : ℝ := left * (blockCounts x).1 + right * (blockCounts x).2 +
    loss data (factorEquiv x).1 (factorEquiv x).2
  change (value : WithTop ℝ) + A.indicatorTop (factorEquiv x).1 + B.indicatorTop (factorEquiv x).2 =
    (value : WithTop ℝ) + S.indicatorTop x
  by_cases ha : (factorEquiv x).1 ∈ A <;> by_cases hb : (factorEquiv x).2 ∈ B <;>
    simp [hS, ha, hb, Set.indicatorTop_of_mem, Set.indicatorTop_of_notMem]

end FactorCoordinates
end NMF

/-- With nonnegative budgets, the constrained sparse NMF objective is semialgebraic
in the factor entries. -/
theorem NMF.isSemialgebraic_constrainedObjective {rows rank cols : ℕ}
    (data : Matrix (Fin rows) (Fin cols) ℝ) (leftBudget rightBudget : ℝ)
    (hLeft : 0 ≤ leftBudget) (hRight : 0 ≤ rightBudget) :
    Function.isSemialgebraic
      (fun point : ((Fin rows × Fin rank) ⊕ (Fin rank × Fin cols)) → ℝ ↦
        NMF.constrainedObjective data leftBudget rightBudget (NMF.factorEquiv point)) := by
  -- Use the zero patterns whose constant counts meet both budgets.
  rw [NMF.constrainedInCoordinates]
  obtain ⟨L, hL⟩ := NMF.existsLossPolynomial (r := Fin rank) data
  simpa only [hL] using isSemialgebraicSparseValue L (fun _ ↦ 0)
    {c | (c.1 : ℝ) ≤ leftBudget ∧ (c.2 : ℝ) ≤ rightBudget}

/-- With strictly positive weights, the penalized sparse NMF objective is semialgebraic
in the factor entries. -/
theorem NMF.isSemialgebraic_penalizedObjective {rows rank cols : ℕ}
    (data : Matrix (Fin rows) (Fin cols) ℝ) (leftWeight rightWeight : ℝ)
    (hLeft : 0 < leftWeight) (hRight : 0 < rightWeight) :
    Function.isSemialgebraic
      (fun point : ((Fin rows × Fin rank) ⊕ (Fin rank × Fin cols)) → ℝ ↦
        NMF.penalizedObjective data leftWeight rightWeight (NMF.factorEquiv point)) := by
  -- On each zero pattern, the weighted count contributes only a constant polynomial.
  rw [NMF.penalizedInCoordinates]
  obtain ⟨L, hL⟩ := NMF.existsLossPolynomial (r := Fin rank) data
  simpa only [hL] using isSemialgebraicSparseValue L
    (fun c ↦ leftWeight * c.1 + rightWeight * c.2) Set.univ

/-- For a finite family of continuous coordinates, all nonzero
coordinates at a point stay nonzero nearby, so the Hamming count cannot decrease. -/
private lemma eventuallyHammingNormGe {ι Y : Type*} [Fintype ι] [TopologicalSpace Y]
    (f : ι → Y → ℝ) (hf : ∀ i, Continuous (f i)) (x : Y) :
    ∀ᶠ y in 𝓝 x, hammingNorm (fun i ↦ f i x) ≤ hammingNorm (fun i ↦ f i y) := by
  classical
  -- Take the common neighborhood of the finitely many nonvanishing tests.
  have h : ∀ᶠ y in 𝓝 x, ∀ i, f i x ≠ 0 → f i y ≠ 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : f i x = 0
    · exact Eventually.of_forall fun _ hn ↦ (hn hi).elim
    · exact ((hf i).continuousAt.eventually_ne hi).mono fun _ hy _ ↦ hy
  filter_upwards [h] with y hy
  refine Finset.card_le_card ?_
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hy i hi.2⟩

section SparseRegularity

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Both block counts are locally bounded below by their values
at the base point in the coordinate topology. -/
private lemma eventuallyBlockCountsGe (x : α ⊕ β → ℝ) :
    ∀ᶠ y in 𝓝 x, blockCounts x ≤ blockCounts y := by
  -- Apply support persistence to the two subfamilies of coordinate evaluations.
  filter_upwards [eventuallyHammingNormGe (fun i y ↦ y (Sum.inl i))
    (fun i ↦ continuous_apply (Sum.inl i)) x,
    eventuallyHammingNormGe (fun j y ↦ y (Sum.inr j))
      (fun j ↦ continuous_apply (Sum.inr j)) x] with y hyL hyR
  exact ⟨hyL, hyR⟩

/-- A sparse objective is proper on Euclidean coordinates if
the zero count pair is admissible. -/
private lemma properSparseValue (loss : (α ⊕ β → ℝ) → ℝ) (penalty : ℕ × ℕ → ℝ)
    (allowed : Set (ℕ × ℕ)) (hzero : 0 ∈ allowed) :
    WithTop.IsProper (sparseValue loss penalty allowed ∘
      (WithLp.ofLp : EuclideanSpace ℝ (α ⊕ β) → _)) := by
  -- The zero vector is nonnegative and has zero count in each block.
  have hc : blockCounts (0 : α ⊕ β → ℝ) = 0 := by
    simp only [blockCounts, Pi.zero_comp, hammingNorm_zero, Prod.zero_eq_mk]
  have ha : blockCounts (0 : α ⊕ β → ℝ) ∈ allowed := hc.symm ▸ hzero
  have hv := (sparseValue_eq_coe_iff loss penalty allowed 0 _).mpr ⟨⟨fun _ ↦ le_rfl, ha⟩, rfl⟩
  have hfinite : sparseValue loss penalty allowed 0 < ⊤ := hv.symm ▸ WithTop.coe_lt_top _
  exact ⟨WithLp.toLp 2 0, hfinite⟩

/-- A continuous loss gives a lower semicontinuous sparse
objective when the count penalty is monotone and admissibility is downward closed. -/
private lemma lscSparseValue {loss : (α ⊕ β → ℝ) → ℝ} (hLoss : Continuous loss)
    {penalty : ℕ × ℕ → ℝ} (hPenalty : Monotone penalty)
    {allowed : Set (ℕ × ℕ)} (hAllowed : IsLowerSet allowed) :
    LowerSemicontinuous (sparseValue loss penalty allowed) := by
  classical
  intro x threshold ht
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp (ht.trans_le le_top).ne
  let feasible (y : α ⊕ β → ℝ) := (∀ i, 0 ≤ y i) ∧ blockCounts y ∈ allowed
  have htop (y : α ⊕ β → ℝ) (hy : ¬ feasible y) : sparseValue loss penalty allowed y = ⊤ := by
    by_contra hne
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
    exact hy ((sparseValue_eq_coe_iff loss penalty allowed y v).mp hv.symm).1
  by_cases hx : feasible x
  · -- The nearby loss exceeds the threshold after subtracting the base penalty.
    have hv := (sparseValue_eq_coe_iff loss penalty allowed x _).mpr ⟨hx, rfl⟩
    have ht' : t < penalty (blockCounts x) + loss x := WithTop.coe_lt_coe.mp (hv ▸ ht)
    have hcont : ContinuousAt (fun y ↦ penalty (blockCounts x) + loss y) x :=
      continuousAt_const.add hLoss.continuousAt
    have hloss : ∀ᶠ y in 𝓝 x, t < penalty (blockCounts x) + loss y :=
      hcont.tendsto (Ioi_mem_nhds ht')
    filter_upwards [eventuallyBlockCountsGe x, hloss] with y hyc hyl
    by_cases hy : feasible y
    · rw [(sparseValue_eq_coe_iff loss penalty allowed y _).mpr ⟨hy, rfl⟩]
      exact WithTop.coe_lt_coe.mpr (hyl.trans_le (add_le_add_left (hPenalty hyc) _))
    · rw [htop y hy]
      exact WithTop.coe_lt_top t
  · -- A failed cone test or budget test persists in a neighborhood.
    have hout : ∀ᶠ y in 𝓝 x, ¬ feasible y := by
      by_cases hcone : ∀ i, 0 ≤ x i
      · have hfail : blockCounts x ∉ allowed := fun ha ↦ hx ⟨hcone, ha⟩
        filter_upwards [eventuallyBlockCountsGe x] with y hy hyf
        exact hfail (hAllowed hy hyf.2)
      · obtain ⟨i, hi⟩ := not_forall.mp hcone
        have hi' : x i < 0 := lt_of_not_ge hi
        have hneg : ∀ᶠ y in 𝓝 x, y i < 0 :=
          (continuous_apply i).continuousAt.tendsto (Iio_mem_nhds hi')
        filter_upwards [hneg] with y hy hyf
        exact hy.not_ge (hyf.1 i)
    filter_upwards [hout] with y hy
    rw [htop y hy]
    exact WithTop.coe_lt_top t

end SparseRegularity

/-- The loss is continuous in the raw coordinates of the factors. -/
private lemma NMF.continuousLossInCoordinates {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (data : Matrix m n ℝ) :
    Continuous (fun x : (m × r) ⊕ (r × n) → ℝ ↦ loss data (factorEquiv x).1 (factorEquiv x).2) := by
  -- Identify the loss with polynomial evaluation, which is continuous.
  obtain ⟨L, hL⟩ := existsLossPolynomial (r := r) data
  exact (funext hL) ▸ L.continuous_eval

/-- A semialgebraic sparse objective with continuous loss,
monotone penalty and downward-closed budgets admitting zero is KL. -/
private lemma isKLSparseValue {α β : Type*} [Fintype α] [Fintype β]
    {loss : (α ⊕ β → ℝ) → ℝ} {penalty : ℕ × ℕ → ℝ} {allowed : Set (ℕ × ℕ)}
    (hSemi : Function.isSemialgebraic (sparseValue loss penalty allowed))
    (hLoss : Continuous loss) (hPenalty : Monotone penalty)
    (hAllowed : IsLowerSet allowed) (hzero : 0 ∈ allowed) :
    KurdykaLojasiewicz.IsKL (sparseValue loss penalty allowed ∘
      (WithLp.ofLp : EuclideanSpace ℝ (α ⊕ β) → _)) := by
  -- Transfer semicontinuity to the Euclidean coordinate topology.
  exact KurdykaLojasiewicz.isKL_of_semialgebraic_coordinates
    (properSparseValue loss penalty allowed hzero)
    ((lscSparseValue hLoss hPenalty hAllowed).comp (PiLp.continuous_ofLp 2 _)) hSemi

/-- With nonnegative budgets, the constrained sparse NMF objective satisfies the
Kurdyka–Łojasiewicz property on the Euclidean space of factor entries. -/
theorem NMF.isKL_constrainedObjective {rows rank cols : ℕ}
    (data : Matrix (Fin rows) (Fin cols) ℝ) (leftBudget rightBudget : ℝ)
    (hLeft : 0 ≤ leftBudget) (hRight : 0 ≤ rightBudget) :
    KurdykaLojasiewicz.IsKL
      (fun point : EuclideanSpace ℝ ((Fin rows × Fin rank) ⊕ (Fin rank × Fin cols)) ↦
        NMF.constrainedObjective data leftBudget rightBudget
          (NMF.factorEquiv (WithLp.ofLp point))) := by
  -- The admissible count pairs are downward closed, with no penalty term.
  have hbudget : IsLowerSet {c : ℕ × ℕ | (c.1 : ℝ) ≤ leftBudget ∧ (c.2 : ℝ) ≤ rightBudget} :=
    fun _ _ hab hb ↦ ⟨(Nat.cast_le.mpr hab.1).trans hb.1, (Nat.cast_le.mpr hab.2).trans hb.2⟩
  have hzero : (0 : ℕ × ℕ) ∈ {c : ℕ × ℕ | (c.1 : ℝ) ≤ leftBudget ∧ (c.2 : ℝ) ≤ rightBudget} := by
    simpa only [Set.mem_ofPred_eq, Prod.zero_eq_mk, Nat.cast_zero] using And.intro hLeft hRight
  have hmodel := NMF.constrainedInCoordinates (r := Fin rank) data leftBudget rightBudget
  have hSemi := NMF.isSemialgebraic_constrainedObjective (rank := rank) data
    leftBudget rightBudget hLeft hRight
  rw [hmodel] at hSemi
  have hKL := isKLSparseValue hSemi (NMF.continuousLossInCoordinates (r := Fin rank) data)
    (fun _ _ _ ↦ le_rfl) hbudget hzero
  rw [← hmodel] at hKL
  exact hKL

/-- With strictly positive weights, the penalized sparse NMF objective satisfies the
Kurdyka–Łojasiewicz property on the Euclidean space of factor entries. -/
theorem NMF.isKL_penalizedObjective {rows rank cols : ℕ}
    (data : Matrix (Fin rows) (Fin cols) ℝ) (leftWeight rightWeight : ℝ)
    (hLeft : 0 < leftWeight) (hRight : 0 < rightWeight) :
    KurdykaLojasiewicz.IsKL
      (fun point : EuclideanSpace ℝ ((Fin rows × Fin rank) ⊕ (Fin rank × Fin cols)) ↦
        NMF.penalizedObjective data leftWeight rightWeight
          (NMF.factorEquiv (WithLp.ofLp point))) := by
  -- All count pairs are admissible, and nonnegative weights preserve count monotonicity.
  have hpenalty : Monotone (fun c : ℕ × ℕ ↦ leftWeight * c.1 + rightWeight * c.2) :=
    fun _ _ hab ↦ add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab.1) hLeft.le)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab.2) hRight.le)
  have hmodel := NMF.penalizedInCoordinates (r := Fin rank) data leftWeight rightWeight
  have hSemi := NMF.isSemialgebraic_penalizedObjective (rank := rank) data
    leftWeight rightWeight hLeft hRight
  rw [hmodel] at hSemi
  have hKL := isKLSparseValue hSemi (NMF.continuousLossInCoordinates (r := Fin rank) data)
    hpenalty (fun _ _ _ _ ↦ Set.mem_univ _) (Set.mem_univ _)
  rw [← hmodel] at hKL
  exact hKL
