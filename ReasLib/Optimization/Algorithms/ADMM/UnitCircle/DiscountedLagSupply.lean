module

public import ReasLib.Optimization.Algorithms.ADMM.DiscountedPairing
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagSupply
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Symbol
public import ReasLib.Optimization.Problems.ADMM.SubgradientInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discounted finite-lag supply inequalities

Square summability of the discounted point and normal histories gives absolute
summability of the weighted lag pairings and the two block supplies. If the
histories lie on subgradient graphs containing the origin, the subgradient
inequalities bound the supply below by the weighted origin pairing plus a
signed correction involving the graph heights.

The finite-lag correction tends to zero as the discount tends to one. Near
one, the two block estimates retain at least half the weight on the origin
pairing. Changing the initial data affects only a finite prefix of the supply.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

public section

open scoped BigOperators Topology
open ADMM.ConvergenceProof (coordinateSquare)
open Filter

namespace ADMM.UnitCircle.Supply

/-- The two-direction supply at a fixed lag is absolutely summable whenever
the discounted point and normal sequences are square summable. -/
theorem summable_weighted_lagSupply {m : ℕ} {x g : ℕ → Fin m → ℝ} {α : ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a b : ℝ) (j : ℕ) :
    Summable (fun k ↦ timeWeight α k * lagSupply x g a b j k) := by
  have hxd : Summable (fun k ↦ timeWeight α k * coordinateSquare (zeroDelay x j k)) := by
    simpa only [coordinateSquare_zeroDelay, Function.comp_def] using
      (weighted_zeroDelay hx j).1
  have hgd : Summable (fun k ↦ timeWeight α k * coordinateSquare (zeroDelay g j k)) := by
    simpa only [coordinateSquare_zeroDelay, Function.comp_def] using
      (weighted_zeroDelay hg j).1
  have h₁ := summable_weighted_dot hg hx
  have h₂ := summable_weighted_dot hg hxd
  have h₃ := summable_weighted_dot hgd hxd
  have h₄ := summable_weighted_dot hgd hx
  apply (((h₁.sub h₂).mul_left a).add ((h₃.sub h₄).mul_left b)).congr
  intro k
  simp only [lagSupply, dotProduct_sub]
  ring

/-- Discounted graph heights are absolutely summable when the origin and every
point-normal pair are on the subgradient graph and the two discounted square
sums converge. The heights lie between zero and the origin pairing. -/
theorem summable_weighted_graphValue {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x g : ℕ → Fin m → ℝ} {α : ℝ} (hzero : IsSubgradientAt f 0 0)
    (hgraph : ∀ k, IsSubgradientAt f (g k) (x k))
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) :
    Summable (fun k ↦ timeWeight α k * graphValue f (x k)) := by
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (timeWeight_nonneg α k) (graphValue_bounds hzero (hgraph k)).1)
    (fun k ↦ mul_le_mul_of_nonneg_left (graphValue_bounds hzero (hgraph k)).2
      (timeWeight_nonneg α k))
    (summable_weighted_dot hg hx)

/-- For nonnegative lag coefficients, the discounted lag supply is bounded below
by the summed signed potential difference. Reindexing multiplies the discounted
graph-height total by the exact factor `(a - b) * (1 - α^(2*j))`. -/
theorem weighted_lag_lower {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x g : ℕ → Fin m → ℝ} {α : ℝ} (hzero : IsSubgradientAt f 0 0)
    (hgraph : ∀ k, IsSubgradientAt f (g k) (x k))
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    (a - b) * (1 - timeWeight α j) * (∑' k, timeWeight α k * graphValue f (x k)) ≤
      ∑' k, timeWeight α k * lagSupply x g a b j k := by
  have hv := summable_weighted_graphValue hzero hgraph hx hg
  have hvd := weighted_zeroDelay hv j
  have hs : Summable (fun k ↦ timeWeight α k *
      ((a - b) * (graphValue f (x k) - zeroDelay (graphValue f ∘ x) j k))) := by
    apply ((hv.sub hvd.1).mul_left (a - b)).congr
    intro k
    simp only [Function.comp_def]
    ring
  have h := hs.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
    (lagSupply_lower hzero hgraph ha hb j k) (timeWeight_nonneg α k))
    (summable_weighted_lagSupply hx hg a b j)
  have heq : (∑' k, timeWeight α k *
      ((a - b) * (graphValue f (x k) - zeroDelay (graphValue f ∘ x) j k))) =
      (a - b) * (1 - timeWeight α j) *
        (∑' k, timeWeight α k * graphValue f (x k)) := by
    calc
      _ = (∑' k, (a - b) * (timeWeight α k * graphValue f (x k) -
          timeWeight α k * zeroDelay (graphValue f ∘ x) j k)) := by
        apply tsum_congr
        intro k
        ring
      _ = _ := by
        simp only [Function.comp_def]
        rw [tsum_mul_left, hv.tsum_sub hvd.1, hvd.2]
        ring
  rwa [heq] at h

/-- The actual convex supply in one graph block, excluding the residual square. -/
@[expose] noncomputable def blockSupply {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (x g : ℕ → Fin m → ℝ) (k : ℕ) : ℝ :=
  c.omega * dotProduct (g k) (x k) + ∑ i : Fin ℓ,
    lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k

/-- Changing only the initial point and normal leaves every block supply at index
`k ≥ ℓ + 1` unchanged for lag weights of length `ℓ`. -/
theorem blockSupply_eq_after_prefix {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (x g xBar gBar : ℕ → Fin m → ℝ)
    (hx : ∀ k, 0 < k → xBar k = x k) (hg : ∀ k, 0 < k → gBar k = g k)
    (k : ℕ) (hk : ℓ + 1 ≤ k) : blockSupply c b xBar gBar k = blockSupply c b x g k := by
  have hk0 : 0 < k := by omega
  unfold blockSupply
  rw [hx k hk0, hg k hk0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val + 1 ≤ k := by have := i.isLt; omega
  have hprev : 0 < k - (i.val + 1) := by have := i.isLt; omega
  simp only [lagSupply, zeroDelay, ite_eq_left hi, hx _ hk0, hg _ hk0,
    hx _ hprev, hg _ hprev]

/-- The coefficient of the graph height remaining after summing lag differences. -/
@[expose] noncomputable def discountCorrection {ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (α : ℝ) : ℝ :=
  ∑ i : Fin ℓ, (c.backward b i - c.forward b i) * (1 - timeWeight α (i.val + 1))

/-- A finite-lag block supply is absolutely summable under the discount whenever
the point and normal sequences are both discounted square summable. -/
theorem summable_weighted_blockSupply {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    {x g : ℕ → Fin m → ℝ} {α : ℝ}
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) :
    Summable (fun k ↦ timeWeight α k * blockSupply c b x g k) := by
  have hsum := summable_sum (s := Finset.univ) (fun i _ ↦
    summable_weighted_lagSupply hx hg (c.backward b i) (c.forward b i) (i.val + 1))
  apply (((summable_weighted_dot hg hx).mul_left c.omega).add hsum).congr
  intro k
  simp only [blockSupply, mul_add, Finset.mul_sum]
  ring

/-- For discounted square-summable point and normal sequences, the real block
supply total splits into the weighted current pairing and the finite sum of
absolutely convergent lag totals. -/
theorem weighted_blockSupply_eq_totals {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) :
    (∑' k, timeWeight α k * blockSupply c b x g k) =
      c.omega * (∑' k, timeWeight α k * dotProduct (g k) (x k)) +
      ∑ i : Fin ℓ, ∑' k, timeWeight α k *
        lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k := by
  have hp := summable_weighted_dot hg hx
  have hl : ∀ i : Fin ℓ, Summable (fun k ↦ timeWeight α k *
      lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k) :=
    fun i ↦ summable_weighted_lagSupply hx hg _ _ _
  have hsum := summable_sum (s := Finset.univ) (fun i _ ↦ hl i)
  calc
    _ = ∑' k, (c.omega * (timeWeight α k * dotProduct (g k) (x k)) +
        ∑ i : Fin ℓ, timeWeight α k *
          lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k) := by
      apply tsum_congr
      intro k
      simp only [blockSupply, mul_add, Finset.mul_sum]
      ring
    _ = _ := by
      rw [(hp.mul_left c.omega).tsum_add hsum, tsum_mul_left,
        Summable.tsum_finsetSum (fun i _ ↦ hl i)]

/-- On a subgradient graph containing the origin, the discounted block supply
is bounded below by the weighted origin pairing plus the signed discount
correction times the discounted graph height, under discounted square summability. -/
theorem weighted_blockSupply_lower {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    {f : (Fin m → ℝ) → EReal} {x g : ℕ → Fin m → ℝ} {α : ℝ}
    (hzero : IsSubgradientAt f 0 0)
    (hgraph : ∀ k, IsSubgradientAt f (g k) (x k))
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) :
    c.omega * (∑' k, timeWeight α k * dotProduct (g k) (x k)) +
      discountCorrection c b α * (∑' k, timeWeight α k * graphValue f (x k)) ≤
      ∑' k, timeWeight α k * blockSupply c b x g k := by
  have hp := summable_weighted_dot hg hx
  have hl : ∀ i : Fin ℓ, Summable (fun k ↦ timeWeight α k *
      lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k) :=
    fun i ↦ summable_weighted_lagSupply hx hg _ _ _
  have hsum := summable_sum (s := Finset.univ) (fun i _ ↦ hl i)
  have heq : (∑' k, timeWeight α k * blockSupply c b x g k) =
      c.omega * (∑' k, timeWeight α k * dotProduct (g k) (x k)) +
      ∑ i : Fin ℓ, ∑' k, timeWeight α k *
        lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k := by
    calc
      _ = ∑' k, (c.omega * (timeWeight α k * dotProduct (g k) (x k)) +
          ∑ i : Fin ℓ, timeWeight α k *
            lagSupply x g (c.backward b i) (c.forward b i) (i.val + 1) k) := by
        apply tsum_congr
        intro k
        simp only [blockSupply, mul_add, Finset.mul_sum]
        ring
      _ = _ := by
        rw [(hp.mul_left c.omega).tsum_add hsum, tsum_mul_left,
          Summable.tsum_finsetSum (fun i _ ↦ hl i)]
  rw [heq]
  apply add_le_add le_rfl
  rw [discountCorrection, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact weighted_lag_lower hzero hgraph hx hg (c.backward_nonneg b i)
    (c.forward_nonneg b i) (i.val + 1)

/-- If a nonnegative potential is bounded by the merit, a signed perturbation
with magnitude at most half the nonnegative merit weight leaves at least
half the weighted merit. -/
theorem half_origin_merit_le {ω σ ψ M : ℝ} (hω : 0 ≤ ω)
    (hσ : |σ| ≤ ω / 2) (hψ : 0 ≤ ψ) (hψM : ψ ≤ M) :
    (ω / 2) * M ≤ ω * M + σ * ψ := by
  have hM : 0 ≤ M := hψ.trans hψM
  have hs : -(ω / 2) ≤ σ := (abs_le.mp hσ).1
  have h₁ := mul_le_mul_of_nonneg_right hs hψ
  have h₂ := mul_le_mul_of_nonneg_left hψM (show 0 ≤ ω / 2 by positivity)
  nlinarith

/-- When the origin and every point-normal pair lie on the subgradient graph, the
discounted block supply is bounded below by half the nonnegative origin-pairing
merit, scaled by the current-pairing weight, provided the point and normal
sequences are discounted square summable and the correction has magnitude at
most half that weight. -/
theorem discounted_convex_supply {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    {f : (Fin m → ℝ) → EReal} {x g : ℕ → Fin m → ℝ} {α : ℝ}
    (hzero : IsSubgradientAt f 0 0)
    (hgraph : ∀ k, IsSubgradientAt f (g k) (x k))
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (hcorrection : |discountCorrection c b α| ≤ c.omega / 2) :
    0 ≤ (c.omega / 2) * (∑' k, timeWeight α k * dotProduct (g k) (x k)) ∧
      (c.omega / 2) * (∑' k, timeWeight α k * dotProduct (g k) (x k)) ≤
        ∑' k, timeWeight α k * blockSupply c b x g k := by
  have hb := fun k ↦ graphValue_bounds hzero (hgraph k)
  have hM : ∀ k, 0 ≤ dotProduct (g k) (x k) := fun k ↦ (hb k).1.trans (hb k).2
  have htotalM : 0 ≤ ∑' k, timeWeight α k * dotProduct (g k) (x k) :=
    tsum_nonneg (fun k ↦ mul_nonneg (timeWeight_nonneg α k) (hM k))
  refine ⟨mul_nonneg (div_nonneg c.omega_pos.le (by norm_num)) htotalM, ?_⟩
  have hv := summable_weighted_graphValue hzero hgraph hx hg
  have hp := summable_weighted_dot hg hx
  have hv0 : 0 ≤ ∑' k, timeWeight α k * graphValue f (x k) :=
    tsum_nonneg (fun k ↦ mul_nonneg (timeWeight_nonneg α k) (hb k).1)
  have hvM : (∑' k, timeWeight α k * graphValue f (x k)) ≤
      ∑' k, timeWeight α k * dotProduct (g k) (x k) :=
    hv.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hb k).2
      (timeWeight_nonneg α k)) hp
  exact (half_origin_merit_le c.omega_pos.le hcorrection hv0 hvM).trans
    (weighted_blockSupply_lower c b hzero hgraph hx hg)

/-- For graph interpolation data with discounted square-summable points and
normals, the discounted origin pairing sum times half the current-pairing
weight is nonnegative and bounded above by the discounted block supply when
the correction has magnitude at most half that weight. -/
theorem discounted_supply_of_graphData {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    {x g : ℕ → Fin m → ℝ} {α : ℝ} (D : GraphData x g)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (hcorrection : |discountCorrection c b α| ≤ c.omega / 2) :
    0 ≤ (c.omega / 2) * (∑' k, timeWeight α k * dotProduct (g k) (x k)) ∧
      (c.omega / 2) * (∑' k, timeWeight α k * dotProduct (g k) (x k)) ≤
        ∑' k, timeWeight α k * blockSupply c b x g k :=
  discounted_convex_supply c b (supportObjective_zero_graph D)
    (supportObjective_graph D) hx hg hcorrection

/-- Every finite set of lag weights has a vanishing discount correction at
one, so the half-origin estimate holds throughout a neighborhood of one. -/
theorem discountCorrection_tendsto {ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2) :
    Tendsto (discountCorrection c b) (𝓝 (1 : ℝ)) (𝓝 0) := by
  have hId : Tendsto (fun α : ℝ ↦ α) (𝓝 (1 : ℝ)) (𝓝 1) := tendsto_id
  have hOne : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝 (1 : ℝ)) (𝓝 1) := tendsto_const_nhds
  have h : Tendsto
      (fun α : ℝ ↦ ∑ i : Fin ℓ, (c.backward b i - c.forward b i) *
        (1 - α ^ (2 * (i.val + 1)))) (𝓝 1)
      (𝓝 (∑ i : Fin ℓ, (c.backward b i - c.forward b i) *
        (1 - (1 : ℝ) ^ (2 * (i.val + 1))))) :=
    tendsto_finsetSum Finset.univ (fun i _ ↦
      (hOne.sub (hId.pow (2 * (i.val + 1)))).const_mul
        (c.backward b i - c.forward b i))
  change Tendsto (fun α : ℝ ↦ ∑ i : Fin ℓ,
    (c.backward b i - c.forward b i) * (1 - α ^ (2 * (i.val + 1)))) _ _
  simpa only [one_pow, sub_self, mul_zero, Finset.sum_const_zero] using h

/-- In a neighborhood of discount one, the magnitude of the discount correction
is at most half the origin-pairing weight simultaneously for both blocks. -/
theorem eventually_discountCorrection_small {ℓ : ℕ} (c : LagWeights ℓ) :
    ∀ᶠ α : ℝ in 𝓝 (1 : ℝ), ∀ b : Fin 2,
      |discountCorrection c b α| ≤ c.omega / 2 := by
  apply Filter.eventually_all.mpr
  intro b
  have h := (discountCorrection_tendsto c b).abs
  have hsmall : ∀ᶠ α : ℝ in 𝓝 (1 : ℝ), |discountCorrection c b α| < c.omega / 2 :=
    (tendsto_order.1 h).2 _ (by simpa using (show 0 < c.omega / 2 from div_pos c.omega_pos (by norm_num)))
  exact hsmall.mono (fun _ hα ↦ hα.le)

end ADMM.UnitCircle.Supply

namespace ADMM.UnitCircle.Initialized

open Supply

/-- The time-weighted sum of the two block supplies is summable when the point and normal
histories are square summable with the same discount in each block. -/
theorem summable_totalSupply {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (x g : Fin 2 → ℕ → Fin m → ℝ)
    (hx : ∀ b, SquareSummable α (x b)) (hg : ∀ b, SquareSummable α (g b)) :
    Summable (fun k ↦ timeWeight α k * (∑ b : Fin 2, blockSupply c b (x b) (g b) k)) := by
  apply (summable_sum (s := Finset.univ) (fun b _ ↦
    summable_weighted_blockSupply c b (hx b) (hg b))).congr
  intro k
  simp only [Finset.mul_sum]

/-- For point and normal histories that are square summable with the same discount in each
block, the discounted time sum of the total supply equals the sum of the two block time sums. -/
theorem tsum_totalSupply {m ℓ : ℕ} (c : LagWeights ℓ) (α : ℝ)
    (x g : Fin 2 → ℕ → Fin m → ℝ)
    (hx : ∀ b, SquareSummable α (x b)) (hg : ∀ b, SquareSummable α (g b)) :
    (∑' k, timeWeight α k * (∑ b : Fin 2, blockSupply c b (x b) (g b) k)) =
      ∑ b : Fin 2, ∑' k, timeWeight α k * blockSupply c b (x b) (g b) k := by
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun b _ ↦ summable_weighted_blockSupply c b (hx b) (hg b))

end ADMM.UnitCircle.Initialized
