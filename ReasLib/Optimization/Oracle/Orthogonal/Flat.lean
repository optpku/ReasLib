/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A direction in a section of a cube

For a subspace of dimension at least q, choose a point of largest
Euclidean norm in its intersection with the unit cube. At least q of its
coordinates have modulus one. Normalizing this point avoids losing a
factor equal to the square root of the full dimension.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

open Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "V" => EuclideanSpace ℝ ι

theorem norm_bound (x : V) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, |x i| ≤ d) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * d := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : ι, d^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = _ := by simp

private theorem tangent (a : κ → V) (s : Finset ι)
    (hc : Fintype.card κ + s.card < Fintype.card ι) :
    ∃ y : V, y ≠ 0 ∧ (∀ j, ⟪a j, y⟫ = 0) ∧ (∀ i ∈ s, y i = 0) := by
  let L : V →ₗ[ℝ] (κ ⊕ ↥s → ℝ) :=
    LinearMap.pi (fun j => Sum.elim (fun k => innerₗ _ (a k))
      (fun i : ↥s => (PiLp.proj 2 (fun _ : ι => ℝ) i.val).toLinearMap) j)
  have hl : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_euclideanSpace, Module.finrank_pi, Fintype.card_sum, Fintype.card_coe]
    exact hc)
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  change L y = 0 at hy
  exact ⟨y, hne, fun j => congrFun hy (.inl j), fun i hi => congrFun hy (.inr ⟨i,hi⟩)⟩

private theorem faces (a : κ → V) (x : V) (ha : ∀ j, ⟪a j, x⟫ = 0)
    (hx : ∀ i, |x i| ≤ 1)
    (hmax : ∀ y : V, (∀ j, ⟪a j, y⟫ = 0) → (∀ i, |y i| ≤ 1) → ‖y‖ ≤ ‖x‖) :
    Fintype.card ι ≤ Fintype.card κ + (Finset.univ.filter fun i => |x i| = 1).card := by
  by_contra! hc
  obtain ⟨y, hy, ht, hs⟩ := tangent a _ hc
  have stay : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |(x + t • y) i| ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : |x i| = 1
    · have hz := hs i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact Eventually.of_forall fun t => by simp [hz, hi]
    have hv : Continuous (fun t : ℝ => |x i + t * y i|) := by fun_prop
    have he := hv.continuousAt (x := 0) |>.eventually (gt_mem_nhds
      (show |x i + 0 * y i| < 1 by simpa using lt_of_le_of_ne (hx i) hi))
    exact he.mono fun _ h => le_of_lt h
  have hbound (t : ℝ) (h : ∀ i, |(x + t • y) i| ≤ 1) : ‖x + t • y‖^2 ≤ ‖x‖^2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hmax _ (fun j => ?_) h) 2
    rw [inner_add_right, real_inner_smul_right, ht, ha, mul_zero, zero_add]
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id (x := 𝓝 (0:ℝ))).neg
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hpos, h₁, h₂⟩ := (hp.and
    ((stay.and (neg.eventually stay)).filter_mono nhdsWithin_le_nhds)).exists
  have p := hbound _ h₁
  have m := hbound _ h₂
  rw [norm_add_sq_real] at p
  rw [neg_smul, ← sub_eq_add_neg, norm_sub_sq_real] at m
  have hne : t • y ≠ 0 := smul_ne_zero hpos.ne' hy
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)]

/-- A vector orthogonal to all the prescribed directions with controlled coordinates. -/
theorem flat_unit (a : κ → V) {q : ℕ} (hq : 0 < q)
    (hc : Fintype.card κ + q ≤ Fintype.card ι) :
    ∃ u : V, ‖u‖ = 1 ∧ (∀ i, |u i| ≤ 1 / Real.sqrt q) ∧ ∀ j, ⟪a j, u⟫ = 0 := by
  let B := {x : V | (∀ j, ⟪a j, x⟫ = 0) ∧ (∀ i, |x i| ≤ 1)}
  have hb : IsClosed B := by
    simp only [B, Set.setOf_and, Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
  have hk : IsCompact B := by
    apply (isCompact_closedBall (0 : V) (Real.sqrt (Fintype.card ι))).of_isClosed_subset hb
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using norm_bound x (by norm_num : (0:ℝ) ≤ 1) hx.2
  obtain ⟨x, ⟨ha, hx⟩, hm⟩ := hk.exists_isMaxOn (show B.Nonempty from ⟨0, by simp [B]⟩)
    continuous_norm.continuousOn
  have hf := faces a x ha hx fun y hy hy' => hm (show y ∈ B from ⟨hy,hy'⟩)
  let s := Finset.univ.filter fun i => |x i| = 1
  have hs : q ≤ s.card := by unfold s; omega
  have hn : Real.sqrt q ≤ ‖x‖ := by
    rw [Real.sqrt_le_iff, EuclideanSpace.real_norm_sq_eq]
    refine ⟨norm_nonneg _, ?_⟩
    calc
      _ ≤ (s.card : ℝ) := by exact_mod_cast hs
      _ = ∑ i ∈ s, x i ^ 2 := by
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by
          rw [← sq_abs, (Finset.mem_filter.mp hi).2, one_pow])]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        sq_nonneg _
  have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hn
  refine ⟨‖x‖⁻¹ • x, ?_, fun i => ?_, fun j => by rw [real_inner_smul_right, ha, mul_zero]⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < ‖x‖⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hx i) (by positivity)).trans
      (by rw [mul_one, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hn)

end ValueAdversary.Orthogonal
