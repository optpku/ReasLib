module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import ReasLib.Analysis.Convex.RecessionCone.Translation
public import ReasLib.Analysis.Convex.RelativeInterior
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences

public section

open Filter
open scoped Topology InnerProductSpace Pointwise

universe u

namespace Set

section

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- Translating a point of `C` repeatedly by a recession direction keeps the whole natural
ray inside `C`. -/
private lemma natCast_smul_add_mem_of_mem_translationRecessionCone {C : Set 𝓗} {x y : 𝓗}
    (hx : x ∈ translationRecessionCone C) (hy : y ∈ C) :
    ∀ n : ℕ, ((n : ℝ) • x + y) ∈ C := by
  intro n
  induction n with
  | zero =>
      simpa using hy
  | succ n ihn =>
      have hstep : x + ((n : ℝ) • x + y) ∈ C := by
        exact (mem_translationRecessionCone_iff.1 hx) (Set.mem_add.2 ⟨x, by simp, (n : ℝ) • x + y, ihn, rfl⟩)
      simpa [Nat.cast_add, add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hstep

/-- For a nonempty convex set `C` in a real inner-product space, every translation recession
direction is a norm limit of points of its convex-cone hull. -/
lemma mem_closure_cone_of_mem_translationRecessionCone {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C)
    {x : 𝓗} (hx : x ∈ translationRecessionCone C) :
    x ∈ closure (cone C) := by
  rcases hC_nonempty with ⟨y, hy⟩
  let z : ℕ → 𝓗 := fun n ↦ (1 / ((n : ℝ) + 1)) • ((((n + 1 : ℕ) : ℝ) • x) + y)
  have hz_mem : ∀ n, z n ∈ cone C := by
    intro n
    have hray_mem : ((((n + 1 : ℕ) : ℝ) • x) + y) ∈ C :=
      natCast_smul_add_mem_of_mem_translationRecessionCone hx hy (n + 1)
    -- Each approximating point is a positive multiple of a point in `C`, hence lies in `cone C`.
    simpa [z, Nat.cast_add] using
      (mem_cone_iff_exists_pos_smul_mem hC_convex).2
        ⟨1 / ((n : ℝ) + 1), by positivity,
          Set.mem_smul_set.mpr ⟨(((n + 1 : ℕ) : ℝ) • x + y), hray_mem, rfl⟩⟩
  have hα_tendsto : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa [Nat.cast_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (0 : ℝ)))
  have hz_model :
      z = fun n : ℕ ↦ x + (1 / (n + 1 : ℝ)) • y := by
    funext n
    have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by
      norm_num [Nat.cast_add]
    have hmul : (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by
      field_simp
    calc
      z n = (1 / ((n : ℝ) + 1)) • ((((n + 1 : ℕ) : ℝ) • x) + y) := rfl
      _ = ((1 / ((n : ℝ) + 1)) * (((n + 1 : ℕ) : ℝ))) • x + (1 / ((n : ℝ) + 1)) • y := by
        rw [smul_add, smul_smul]
      _ = x + (1 / (n + 1 : ℝ)) • y := by
        rw [hcast, hmul]
        simp
  have hy_tendsto : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) • y) atTop (𝓝 ((0 : ℝ) • y)) := by
    simpa using hα_tendsto.smul_const y
  have hz_tendsto : Tendsto z atTop (𝓝 x) := by
    rw [hz_model]
    simpa using tendsto_const_nhds.add hy_tendsto
  -- The explicit recession-ray model sequence converges strongly to `x`.
  exact mem_closure_of_tendsto hz_tendsto (Eventually.of_forall hz_mem)

/-- If `α n • y n` converges and `0 ∉ C`, then the positive
coefficients `α n` are uniformly bounded above. -/
private lemma bddAbove_coefficients_of_tendsto_smul_of_zero_not_mem {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (h0C : (0 : 𝓗) ∉ C) {x : 𝓗}
    {y : ℕ → 𝓗} {α : ℕ → ℝ} (hyC : ∀ n, y n ∈ C) (hα_pos : ∀ n, 0 < α n)
    (hz_tendsto : Tendsto (fun n ↦ α n • y n) atTop (𝓝 x)) :
    BddAbove (Set.range α) := by
  let d : ℝ := Metric.infDist (0 : 𝓗) C
  have hd_pos : 0 < d := by
    exact (hC_closed.notMem_iff_infDist_pos hC_nonempty).1 h0C
  have hz_bdd : Bornology.IsBounded (Set.range fun n ↦ α n • y n) :=
    Metric.isBounded_range_of_tendsto _ hz_tendsto
  obtain ⟨R, hR_pos, hR⟩ := hz_bdd.subset_closedBall_lt 0 (0 : 𝓗)
  refine ⟨R / d, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hd_le_norm : d ≤ ‖y n‖ := by
    have hdist : Metric.infDist (0 : 𝓗) C ≤ dist (0 : 𝓗) (y n) :=
      Metric.infDist_le_dist_of_mem (hyC n)
    simpa [d, dist_eq_norm] using hdist
  have hz_norm_le : ‖α n • y n‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR ⟨n, rfl⟩
  have hmul_le : α n * d ≤ R := by
    have hα_nonneg : 0 ≤ α n := (hα_pos n).le
    have hmul_compare : α n * d ≤ α n * ‖y n‖ := by
      gcongr
    have hz_norm_eq : ‖α n • y n‖ = α n * ‖y n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hα_pos n)]
    exact le_trans hmul_compare (hz_norm_eq ▸ hz_norm_le)
  exact (le_div_iff₀ hd_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_le)

/-- In a closed convex set, the limit of a scaled sequence is a translation recession
direction when the positive scale factors tend to zero. -/
private lemma mem_translationRecessionCone_of_tendsto_zero_smul {C : Set 𝓗}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {x : 𝓗}
    {y : ℕ → 𝓗} {α : ℕ → ℝ} (hyC : ∀ n, y n ∈ C) (hα_pos : ∀ n, 0 < α n)
    (hα_tendsto : Tendsto α atTop (𝓝 (0 : ℝ)))
    (hz_tendsto : Tendsto (fun n ↦ α n • y n) atTop (𝓝 x)) :
    x ∈ translationRecessionCone C := by
  rw [mem_translationRecessionCone_iff]
  have hα_lt_one : ∀ᶠ n in atTop, α n < 1 := by
    exact hα_tendsto (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hα_lt_one
  have hshift : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := Filter.tendsto_add_atTop_nat N
  intro z hz
  rcases Set.mem_add.1 hz with ⟨w, hw, v, hv, rfl⟩
  have hwx : w = x := by simpa using hw
  subst w
  let u : ℕ → 𝓗 := fun n ↦ α (n + N) • y (n + N) + (1 - α (n + N)) • v
  have hu_mem : ∀ n, u n ∈ C := by
    intro n
    have hα_nonneg : 0 ≤ α (n + N) := (hα_pos (n + N)).le
    have hOneSub_nonneg : 0 ≤ 1 - α (n + N) := by
      linarith [hN (n + N) (Nat.le_add_left N n)]
    -- The tail coefficients now lie in `[0, 1]`, so each `u n` is a convex combination in `C`.
    exact (convex_iff_add_mem.1 hC_convex) (hyC (n + N)) hv hα_nonneg hOneSub_nonneg (by ring)
  have hfirst_tendsto : Tendsto (fun n ↦ α (n + N) • y (n + N)) atTop (𝓝 x) := by
    exact hz_tendsto.comp hshift
  have hcoeff_tendsto : Tendsto (fun n ↦ 1 - α (n + N)) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (hα_tendsto.comp hshift)
  have hsecond_tendsto : Tendsto (fun n ↦ (1 - α (n + N)) • v) atTop (𝓝 v) := by
    simpa using hcoeff_tendsto.smul_const v
  have hu_tendsto : Tendsto u atTop (𝓝 (x + v)) := by
    -- The first term converges to `x` and the complementary convex weight converges to `1`.
    simpa [u] using hfirst_tendsto.add hsecond_tendsto
  exact hC_closed.mem_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- If the positive coefficients converge to a positive limit, then the
unscaled points converge to a point of `C`, so the limit lies in `cone C`. -/
private lemma mem_cone_of_tendsto_pos_limit_smul {C : Set 𝓗}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {a : ℝ} {u : 𝓗} {y : ℕ → 𝓗} {α : ℕ → ℝ}
    (hyC : ∀ n, y n ∈ C) (hα_pos : ∀ n, 0 < α n) (hα_tendsto : Tendsto α atTop (𝓝 a))
    (ha : 0 < a) (hz_tendsto : Tendsto (fun n ↦ α n • y n) atTop (𝓝 u)) :
    u ∈ cone C := by
  have hαinv_tendsto : Tendsto (fun n ↦ (α n)⁻¹) atTop (𝓝 a⁻¹) :=
    (tendsto_inv₀ ha.ne').comp hα_tendsto
  have hy_tendsto : Tendsto y atTop (𝓝 (a⁻¹ • u)) := by
    have hy_eq : y = fun n ↦ (α n)⁻¹ • (α n • y n) := by
      funext n
      rw [inv_smul_smul₀ (hα_pos n).ne']
    rw [hy_eq]
    exact hαinv_tendsto.smul hz_tendsto
  have hlimit_mem : a⁻¹ • u ∈ C := by
    -- Closedness returns the strong limit of the subsequence of points in `C`.
    exact hC_closed.mem_of_tendsto hy_tendsto (Eventually.of_forall hyC)
  -- Repackage `u = a • (a⁻¹ • u)` with a positive scalar and a point of `C`.
  exact (mem_cone_iff_exists_pos_smul_mem hC_convex).2
      ⟨a, ha, Set.mem_smul_set.mpr ⟨a⁻¹ • u, hlimit_mem, by
        rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]⟩⟩

-- Proof sketch: the inclusion `cone C ⊆ closure (cone C)` is immediate. For
-- the recession-to-closure inclusion, use the explicit recession-ray sequence
-- `(1 / (n + 1)) • (((n + 1) • x) + y)` with `y ∈ C`. For the reverse inclusion, start from a
-- convergent sequence in `cone C`, decompose each term as a positive multiple of a point in `C`,
-- bound the coefficients away from `+∞` using the positive distance from `0` to `C`, and split on
-- the subsequential coefficient limit.
/-- For a nonempty closed convex set `C` in a real inner-product space with `0 ∉ C`,
the closure of its convex-cone hull is the union of the hull and its translation recession cone. -/
theorem cone_union_translationRecessionCone_eq_closure
    (C : Set 𝓗) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (h0C : (0 : 𝓗) ∉ C) :
    cone C ∪ translationRecessionCone C = closure (cone C) := by
  apply le_antisymm
  · intro x hx
    rcases hx with hx | hx
    · -- The cone is contained in its own closure.
      exact subset_closure hx
    · -- Recession directions admit an explicit strong approximation by cone points.
      exact mem_closure_cone_of_mem_translationRecessionCone hC_nonempty hC_convex hx
  · intro x hx
    rcases mem_closure_iff_seq_limit.mp hx with ⟨z, hz_mem, hz_tendsto⟩
    have hz_repr : ∀ n, ∃ a : ℝ, 0 < a ∧ ∃ y ∈ C, z n = a • y := by
      intro n
      rcases (mem_cone_iff_exists_pos_smul_mem hC_convex).1 (hz_mem n) with
        ⟨a, ha, hzsmul⟩
      rcases Set.mem_smul_set.mp hzsmul with ⟨y, hy, hyEq⟩
      exact ⟨a, ha, y, hy, hyEq.symm⟩
    choose α hα_pos y hyC hz_eq using hz_repr
    have hz_fun : z = fun n ↦ α n • y n := by
      funext n
      exact hz_eq n
    have hscaled_tendsto : Tendsto (fun n ↦ α n • y n) atTop (𝓝 x) := by
      simpa [hz_fun] using hz_tendsto
    have hα_bdd :
        BddAbove (Set.range α) :=
      bddAbove_coefficients_of_tendsto_smul_of_zero_not_mem (C := C) hC_nonempty hC_closed h0C
        (y := y) (α := α) hyC hα_pos hscaled_tendsto
    rcases hα_bdd with ⟨M, hM⟩
    have hM_pos : 0 < M := lt_of_lt_of_le (hα_pos 0) (hM ⟨0, rfl⟩)
    have hα_mem_ball : ∀ n, α n ∈ Metric.closedBall (0 : ℝ) M := by
      intro n
      rw [Metric.mem_closedBall, Real.dist_eq]
      simpa [abs_of_nonneg (hα_pos n).le] using hM ⟨n, rfl⟩
    obtain ⟨a, -, φ, hφ, hα_subseq⟩ :=
      tendsto_subseq_of_bounded Metric.isBounded_closedBall hα_mem_ball
    have ha_nonneg : 0 ≤ a := by
      exact isClosed_Ici.mem_of_tendsto hα_subseq
        (Eventually.of_forall fun n ↦ (hα_pos (φ n)).le)
    have hscaled_subseq : Tendsto (fun n ↦ α (φ n) • y (φ n)) atTop (𝓝 x) := by
      exact hscaled_tendsto.comp hφ.tendsto_atTop
    by_cases ha_zero : a = 0
    · -- When the coefficient limit is `0`, the tail convex-combination argument yields `x ∈ translationRecessionCone C`.
      have hx_rec : x ∈ translationRecessionCone C :=
        mem_translationRecessionCone_of_tendsto_zero_smul hC_closed hC_convex
          (fun n ↦ hyC (φ n)) (fun n ↦ hα_pos (φ n)) (by simpa only [ha_zero, Function.comp_def] using hα_subseq)
          hscaled_subseq
      exact Or.inr hx_rec
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha_zero)
      -- When the coefficient limit is positive, divide out the limit and land back in `cone C`.
      have hx_cone : x ∈ cone C :=
        mem_cone_of_tendsto_pos_limit_smul hC_closed hC_convex (fun n ↦ hyC (φ n))
          (fun n ↦ hα_pos (φ n)) hα_subseq ha_pos hscaled_subseq
      exact Or.inl hx_cone

/-- A nonempty closed convex cone `K` in a real inner product space equals its translation
recession cone, where conicity assumes stability under strictly positive real scaling. -/
theorem translationRecessionCone_eq_self_of_isPositiveCone {K : Set 𝓗}
    (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_cone : IsPositiveCone K) : translationRecessionCone K = K := by
  obtain ⟨x, hx⟩ := hK_nonempty
  have h0 : (0 : 𝓗) ∈ K := by
    -- Positive multiples of a point of `K` converge to zero, which belongs to `K` by closedness.
    have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) • x ∈ K := by
      intro n
      exact hK_cone.smul_subset (by positivity) (Set.smul_mem_smul_set hx)
    have hcoeff : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • x) atTop (𝓝 (0 : 𝓗)) := by
      simpa only [zero_smul] using hcoeff.smul_const x
    exact hK_closed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hAdd : K + K ⊆ K := hK_cone.convex_iff_add_subset.mp hK_convex
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    -- A recession direction translates zero to a point of `K`.
    have hy0 : y + 0 ∈ ({y} : Set 𝓗) + K := Set.add_mem_add (by simp) h0
    simpa only [add_zero] using (mem_translationRecessionCone_iff.mp hy) hy0
  · intro y hy
    rw [mem_translationRecessionCone_iff]
    intro z hz
    rcases Set.mem_add.mp hz with ⟨w, hw, v, hv, rfl⟩
    have hwy : w = y := Set.mem_singleton_iff.mp hw
    subst w
    -- Additive closure keeps the translate by `y ∈ K` inside `K`.
    exact hAdd (Set.add_mem_add hy hv)

end

end Set
