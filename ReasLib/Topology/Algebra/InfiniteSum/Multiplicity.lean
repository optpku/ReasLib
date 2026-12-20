/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series with finite multiplicities

A weight m i can be expanded into a fiber of m i equal terms. Grouping
is valid in regular topological additive groups, and for nonnegative
real series one can also expand weights without a summability hypothesis
on the individual copies.
-/

public section

variable {ι E : Type*} {m : ι → ℕ}

/-- Group the identical terms in each fiber. -/
theorem HasSum.group_fin [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] [RegularSpace E] {a : ι → E} {t : E}
    (h : HasSum (fun p : Σ i, Fin (m i) ↦ a p.1) t) :
    HasSum (fun i ↦ m i • a i) t :=
  h.sigma fun i ↦ by
    simpa using hasSum_fintype (fun _ : Fin (m i) ↦ a i)

theorem Real.summable_sigma_fin_iff {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Summable (fun p : Σ i, Fin (m i) ↦ a p.1) ↔ Summable (fun i ↦ (m i : ℝ) * a i) := by
  rw [summable_sigma_of_nonneg (fun p ↦ ha p.1)]
  rw [and_iff_right (fun _ ↦ (hasSum_fintype _).summable)]
  simp [tsum_fintype]

theorem Real.hasSum_sigma_fin_iff {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {t : ℝ} :
    HasSum (fun p : Σ i, Fin (m i) ↦ a p.1) t ↔ HasSum (fun i ↦ (m i : ℝ) * a i) t := by
  refine ⟨fun h ↦ by simpa using h.group_fin, fun h ↦ ?_⟩
  exact h.sigma_of_hasSum (fun i ↦ by simpa using hasSum_fintype (fun _ : Fin (m i) ↦ a i))
    ((summable_sigma_fin_iff ha).mpr h.summable)

/-- Remove the central term of an integer series, then group opposite
indices in pairs starting at ±1. -/
theorem HasSum.pair_int [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    [T2Space E] {f : ℤ → E} {t : E} (h : HasSum f t) :
    HasSum (fun n : ℕ ↦ f (-(n + 1 : ℤ)) + f (n + 1 : ℤ)) (t - f 0) := by
  have hp : Summable fun n : ℕ ↦ f (n + 1 : ℤ) :=
    h.summable.comp_injective (i := fun n : ℕ ↦ (n + 1 : ℤ)) (by intro a b; simp)
  have hn : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) :=
    h.summable.comp_injective (i := fun n : ℕ ↦ -(n + 1 : ℤ)) (by intro a b; simp)
  rw [← h.tsum_eq, tsum_of_add_one_of_neg_add_one hp hn,
    add_right_comm, add_sub_cancel_right, add_comm]
  exact hn.hasSum.add hp.hasSum
