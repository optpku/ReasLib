/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
public import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
public import ReasLib.Data.NNReal.Bounds
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.CyclicPALM
public import ReasLib.Optimization.Problems.BlockObjective
import ReasLib.Analysis.Calculus.Gradient.PiLp
import ReasLib.Optimization.Algorithms.ProximalGradient.WithTopDescent
import ReasLib.Optimization.Proximal.WithTop.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.WithTop

/-! # Finite length and critical convergence for cyclic PALM -/

public section

open Filter
open scoped Topology BigOperators RealInnerProductSpace

namespace PALM

/-- The real energy sums the finite representatives
of the block costs and the coupling. -/
private noncomputable def realBlockEnergy {ι : Type*} [Fintype ι] {E : ι → Type*}
    (cost : (i : ι) → E i → WithTop ℝ) (coupling : PiLp 2 E → ℝ) (x : PiLp 2 E) : ℝ :=
  (∑ i, (cost i (x i)).untopD 0) + coupling x

/-- A finite cost is the coercion of its real representative. -/
private lemma coeFiniteCost {v : WithTop ℝ} (hv : v < ⊤) :
    (↑(v.untopD 0) : WithTop ℝ) = v := by
  -- Eliminate the finite value into its real representative.
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hv.ne
  rw [WithTop.untopD_coe]

/-- The real and extended energies agree on the
common effective domain of the block costs. -/
private lemma coeRealBlockEnergy {ι : Type*} [Fintype ι] {E : ι → Type*}
    (cost : (i : ι) → E i → WithTop ℝ) (coupling : PiLp 2 E → ℝ) (x : PiLp 2 E)
    (hx : ∀ i, cost i (x i) < ⊤) :
    (realBlockEnergy cost coupling x : WithTop ℝ) = PiLp.blockObjective cost coupling x := by
  -- Cast the real sum termwise and recover each finite cost.
  rw [realBlockEnergy, PiLp.blockObjective_apply, WithTop.coe_add]
  congr 1
  push_cast
  exact Finset.sum_congr rfl (fun i _ ↦ coeFiniteCost (hx i))

/-- Proximal minimization of a proper cost yields
a finite value and a global quadratic support. -/
private lemma proxQuadraticSupport {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {c : ℝ} {a u : E} (hf : WithTop.IsProper f)
    (hu : u ∈ Moreau.prox f c a) :
    f u < ⊤ ∧ ∀ v, f u + ↑(⟪c • (a - u), v - u⟫ - (c / 2) * ‖v - u‖ ^ 2 : ℝ) ≤ f v := by
  have hmin := isMinOn_univ_iff.mp (Moreau.mem_prox_iff.mp hu)
  refine ⟨Moreau.value_lt_top_of_mem_prox hf hu, fun v ↦ ?_⟩
  -- The difference of the penalties is an affine term minus a squared distance.
  have hsplit : v - a = (v - u) + (u - a) := (sub_add_sub_cancel v u a).symm
  have hneg : u - a = -(a - u) := (neg_sub a u).symm
  have hinner : ⟪v - u, u - a⟫ = -⟪a - u, v - u⟫ := by
    rw [real_inner_comm (u - a) (v - u), hneg, inner_neg_left]
  have hpenalty : (c / 2) * ‖u - a‖ ^ 2 - (c / 2) * ‖v - a‖ ^ 2 =
      ⟪c • (a - u), v - u⟫ - (c / 2) * ‖v - u‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hinner, inner_smul_left, RCLike.conj_to_real]
    ring
  have hv := hmin v
  simp only [Moreau.objective_apply] at hv
  let penalty : ℝ := (c / 2) * ‖v - a‖ ^ 2
  have hcancel : f v + (penalty : WithTop ℝ) + ((-penalty : ℝ) : WithTop ℝ) = f v := by
    rw [add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero]
  have hbound := (add_le_add_left hv ((-penalty : ℝ) : WithTop ℝ)).trans_eq hcancel
  rw [← hpenalty, sub_eq_add_neg, WithTop.coe_add, ← add_assoc]
  exact hbound

/-- A sum of differences at adjacent cuts equals the
difference between the first and last cuts. -/
private lemma sumAdjacentDrops {p : ℕ} (e : Fin (p + 1) → ℝ) :
    ∑ i : Fin p, (e i.castSucc - e i.succ) = e 0 - e (Fin.last p) := by
  -- The two splittings of the full cut sum have the same total.
  rw [Finset.sum_sub_distrib]
  have hfirst := Fin.sum_univ_succ e
  have hlast := Fin.sum_univ_castSucc e
  linarith

/-- Consecutive squared block bounds telescope to
a bound on the squared norm of the full update. -/
private lemma sumCutDecrease {p : ℕ} {E : Fin p → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {old next : PiLp 2 E} {a : ℝ}
    {e : Fin (p + 1) → ℝ} (hcut : ∀ i, a * ‖next i - old i‖ ^ 2 ≤ e i.castSucc - e i.succ) :
    a * ‖next - old‖ ^ 2 ≤ e 0 - e (Fin.last p) := by
  -- Sum squared coordinate differences in the product norm.
  have hnorm := PiLp.norm_sq_eq_of_L2 E (next - old)
  simp only [PiLp.sub_apply] at hnorm
  rw [hnorm, Finset.mul_sum, ← sumAdjacentDrops e]
  exact Finset.sum_le_sum (fun i _ ↦ hcut i)

/-- On a finite sweep, the loss of energy at one cut
is the loss of its slice energy, with every frozen cost canceling. -/
private lemma adjacentEnergyDrop {p : ℕ} {E : Fin (p + 1) → Type*}
    (f : (i : Fin (p + 1)) → E i → WithTop ℝ) (H : PiLp 2 E → ℝ)
    (old next : PiLp 2 E) (i : Fin (p + 1)) :
    let x := mixBlocks old next i.castSucc
    let y := mixBlocks old next i.succ
    let h := fun u ↦ H (WithLp.toLp 2 (i.insertNth u (i.removeNth x.ofLp)))
    realBlockEnergy f H x - realBlockEnergy f H y =
      h (old i) + (f i (old i)).untopD 0 - (h (next i) + (f i (next i)).untopD 0) := by
  -- Split both coordinate sums into the active cost and the unchanged costs.
  dsimp only
  have hbefore : WithLp.toLp 2
      (i.insertNth (old i) (i.removeNth (mixBlocks old next i.castSucc).ofLp)) =
      mixBlocks old next i.castSucc := by
    rw [← mixBlocks_castSucc_apply_self old next i, Fin.insertNth_self_removeNth, WithLp.toLp_ofLp]
  rw [hbefore, realBlockEnergy, realBlockEnergy, Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succAbove _ i, mixBlocks_castSucc_apply_self, mixBlocks_succ_eq_insertNth]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth]
  ring

/-- The one-block descent estimate on real
representatives holds for any lower bound on the coefficient margin. -/
private lemma realSliceDecrease {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {l : NNReal} {a c : ℝ}
    {old next : EuclideanSpace ℝ (Fin d)} (hs : ContDiff ℝ 1 h)
    (hl : LipschitzWith l (gradient h)) (hp : WithTop.IsProper f) (hlsc : LowerSemicontinuous f)
    (hb : BddBelow (Set.range f)) (ha : 0 < a) (hm : a ≤ (c - l) / 2)
    (ho : f old < ⊤) (hn : f next < ⊤)
    (hu : next ∈ Moreau.prox f c (old - c⁻¹ • gradient h old)) :
    a * ‖next - old‖ ^ 2 ≤
      h old + (f old).untopD 0 - (h next + (f next).untopD 0) := by
  -- Cast the known slice descent inequality to a real estimate before comparing margins.
  have hlt : (l : ℝ) < c := by linarith
  have hdrop := Moreau.proximal_gradient_sufficient_decrease hs hl hp hlsc hb hlt
    (mem_withTopEffectiveDomain_iff.mpr ho) hu
  have hr : h next + (f next).untopD 0 ≤
      (h old - (c - l) / 2 * ‖next - old‖ ^ 2) + (f old).untopD 0 := by
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, WithTop.coe_add, coeFiniteCost ho, coeFiniteCost hn]
    exact hdrop
  have hscale := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖next - old‖)
  linarith only [hr, hscale]

/-- Quadratic block supports and the derivative
of the coupling give a Fréchet subgradient of the total objective. -/
private lemma frechetOfBlockSupports {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {f : (i : ι) → E i → WithTop ℝ} {H : PiLp 2 E → ℝ} {x W : PiLp 2 E}
    {C : ℝ} (hC : 0 ≤ C) (hx : ∀ i, f i (x i) < ⊤) (hH : DifferentiableAt ℝ H x)
    (hs : ∀ i u, f i (x i) + ↑(⟪W i, u - x i⟫ - C * ‖u - x i‖ ^ 2 : ℝ) ≤ f i u) :
    W + gradient H x ∈ Subdifferential.frechet (WithBot.some ∘ PiLp.blockObjective f H) x := by
  -- The real energy representation ensures finiteness of the support point.
  have hfinite : PiLp.blockObjective f H x < ⊤ :=
    (coeRealBlockEnergy f H x hx) ▸ WithTop.coe_lt_top _
  refine Subdifferential.mem_frechet_iff.mpr
    ⟨WithBot.coe_ne_bot, WithBot.coe_lt_coe.mpr hfinite, ?_⟩
  intro ε hε
  let s := fun (w : PiLp 2 E) i ↦ ⟪W i, w i - x i⟫ - C * ‖w i - x i‖ ^ 2
  have hsum (w : PiLp 2 E) : ∑ i, s w i = ⟪W, w - x⟫ - C * ‖w - x‖ ^ 2 := by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2 E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rfl
  have hpos : 0 < C + 1 := by linarith
  have hrem := hH.hasGradientAt.hasFDerivAt.isLittleO.bound (half_pos hε)
  -- Near `x`, both the second-order penalty and the derivative remainder fit in the error budget.
  filter_upwards [hrem, Metric.ball_mem_nhds x (div_pos (half_pos hε) hpos)] with w hw hball
  rw [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hw
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hpos] at hball
  have hsmall : C * ‖w - x‖ ≤ ε / 2 := by linarith [norm_nonneg (w - x)]
  have hquad : C * ‖w - x‖ ^ 2 ≤ ε / 2 * ‖w - x‖ := by
    simpa only [pow_two, ← mul_assoc] using mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hreal : H x + (⟪W + gradient H x, w - x⟫ - ε * ‖w - x‖) ≤ ∑ i, s w i + H w := by
    rw [hsum, inner_add_left]
    linarith only [neg_le_of_abs_le hw, hquad]
  have hblocks : (∑ i, f i (x i)) + (↑(∑ i, s w i) : WithTop ℝ) ≤ ∑ i, f i (w i) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hs i (w i)
  -- Sum the supports in `WithTop ℝ` so trial points outside the domain are allowed.
  change WithBot.some (PiLp.blockObjective f H x) +
      WithBot.some (↑(⟪W + gradient H x, w - x⟫ - ε * ‖w - x‖ : ℝ) : WithTop ℝ) ≤
    WithBot.some (PiLp.blockObjective f H w)
  rw [← WithBot.coe_add, WithBot.coe_le_coe, PiLp.blockObjective_apply, PiLp.blockObjective_apply,
    add_assoc, ← WithTop.coe_add]
  calc
    _ ≤ (∑ i, f i (x i)) + (↑(∑ i, s w i + H w) : WithTop ℝ) :=
      add_le_add_right (WithTop.coe_le_coe.mpr hreal) _
    _ ≤ _ := by
      rw [WithTop.coe_add, ← add_assoc]
      exact add_le_add_left hblocks _

section

variable {q : ℕ} {n : Fin (q + 1) → ℕ}
  {cost : (i : Fin (q + 1)) → EuclideanSpace ℝ (Fin (n i)) → WithTop ℝ}
  {coupling : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))) → ℝ}
  {L : (i : Fin (q + 1)) → ((j : Fin q) → EuclideanSpace ℝ (Fin (n (i.succAbove j)))) → NNReal}
  {γ : Fin (q + 1) → ℝ} {start : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
  {z : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
  (hBlocks : 2 < q + 1) (hγ : ∀ i, 1 < γ i)
  (hProper : ∀ i, WithTop.IsProper (cost i)) (hLsc : ∀ i, LowerSemicontinuous (cost i))
  (hSmooth : ContDiff ℝ 1 coupling)
  (hObjectiveBelow : BddBelow (Set.range (PiLp.blockObjective cost coupling)))
  (hCostBelow : ∀ i, BddBelow (Set.range (cost i)))
  (hSlices : ∀ i, ReasLib.SliceHasLipschitzGradient (blockSlice coupling i) (L i))
  (hModuli : ∀ i, NNReal.HasPositiveIntervalBounds (fun k ↦
    L i (i.removeNth (mixBlocks (z k) (z (k + 1)) i.castSucc).ofLp)))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded coupling)
  (hRun : IsBlockRun cost coupling L γ start z) (hBounded : Bornology.IsBounded (Set.range z))
  (hKL : KurdykaLojasiewicz.IsKL (PiLp.blockObjective cost coupling))

/-- Fixed multipliers and bounded slice moduli give
a uniform positive descent margin and a uniform upper bound on the proximal coefficients. -/
private lemma uniformBlockCoefficients (hγ : ∀ i, 1 < γ i)
    (hModuli : ∀ i, NNReal.HasPositiveIntervalBounds (fun k ↦
      L i (i.removeNth (mixBlocks (z k) (z (k + 1)) i.castSucc).ofLp))) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ k i,
      let l := (L i (i.removeNth (mixBlocks (z k) (z (k + 1)) i.castSucc).ofLp) : ℝ)
      a ≤ (γ i * l - l) / 2 ∧ γ i * l ≤ C := by
  -- Choose the least blockwise lower margin and the greatest scaled upper bound.
  classical
  choose lo hi hlo hb using fun i ↦ (NNReal.hasPositiveIntervalBounds_iff _).mp (hModuli i)
  let lower := fun i ↦ (γ i - 1) * (lo i : ℝ) / 2
  let upper := fun i ↦ γ i * (hi i : ℝ)
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ lower Finset.univ_nonempty
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ upper Finset.univ_nonempty
  have hg (i) : 0 < γ i := zero_lt_one.trans (hγ i)
  refine ⟨lower imin, upper imax, ?_, mul_nonneg (hg _).le (hi _).coe_nonneg, ?_⟩
  · exact div_pos (mul_pos (sub_pos.mpr (hγ _)) (NNReal.coe_pos.mpr (hlo _))) zero_lt_two
  · intro k i
    dsimp only
    obtain ⟨hl, hu⟩ := hb i k
    refine ⟨(hmin i (Finset.mem_univ i)).trans ?_, ?_⟩
    · dsimp only [lower]
      rw [← sub_one_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hl) (sub_nonneg.mpr (hγ i).le))
        zero_le_two
    · exact (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (hg i).le).trans
        (hmax i (Finset.mem_univ i))

/-- After one sweep every block has finite cost,
independently of the initial cost. -/
private lemma blockRunFinite (hProper : ∀ i, WithTop.IsProper (cost i))
    (hRun : IsBlockRun cost coupling L γ start z) (k : ℕ) (i : Fin (q + 1)) :
    cost i (z (k + 1) i) < ⊤ := by
  -- The step condition provides a proximal minimizer of the proper block cost.
  have hstep : z (k + 1) ∈ blockStep cost coupling L γ (z k) := hRun.2 k
  exact Moreau.value_lt_top_of_mem_prox (hProper i)
    ((mem_blockStep_iff cost coupling L γ (z k) (z (k + 1))).mp hstep i).2

/-- A legal sweep minimizes the active proximal
model whose gradient is evaluated at the old block in the frozen slice. -/
private lemma blockStepAt {old next : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
    (hstep : next ∈ blockStep cost coupling L γ old) (i : Fin (q + 1)) :
    let frozen := i.removeNth (mixBlocks old next i.castSucc).ofLp
    let c : ℝ := γ i * L i frozen
    0 < c ∧ next i ∈ Moreau.prox (cost i) c
      (old i - c⁻¹ • gradient (blockSlice coupling i frozen) (old i)) := by
  -- Replace the coordinate of the preceding cut by the old value.
  simpa only [mixBlocks_castSucc_apply_self old next i] using (mem_blockStep_iff cost coupling L γ old next).mp hstep i

/-- Each legal block update gives a real energy
drop between its adjacent cuts. -/
private lemma adjacentSufficientDecrease {old next : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
    (hProper : ∀ i, WithTop.IsProper (cost i)) (hLsc : ∀ i, LowerSemicontinuous (cost i))
    (hCostBelow : ∀ i, BddBelow (Set.range (cost i)))
    (hSlices : ∀ i, ReasLib.SliceHasLipschitzGradient (blockSlice coupling i) (L i))
    (hstep : next ∈ blockStep cost coupling L γ old) (i : Fin (q + 1))
    (hold : cost i (old i) < ⊤) (hnext : cost i (next i) < ⊤)
    {a : ℝ} (ha : 0 < a) (hmargin :
      let l := (L i (i.removeNth (mixBlocks old next i.castSucc).ofLp) : ℝ)
      a ≤ (γ i * l - l) / 2) :
    a * ‖next i - old i‖ ^ 2 ≤ realBlockEnergy cost coupling (mixBlocks old next i.castSucc) -
      realBlockEnergy cost coupling (mixBlocks old next i.succ) := by
  -- Use the real slice estimate after canceling the frozen costs.
  let frozen := i.removeNth (mixBlocks old next i.castSucc).ofLp
  obtain ⟨hsmooth, hlip⟩ := hSlices i frozen
  have hdrop := realSliceDecrease hsmooth hlip (hProper i) (hLsc i) (hCostBelow i) ha hmargin
    hold hnext (blockStepAt hstep i).2
  exact hdrop.trans_eq (adjacentEnergyDrop cost coupling old next i).symm

/-- One legal sweep from finite block costs decreases
real energy by the squared step norm times a common lower margin. -/
private lemma sweepSufficientDecrease {old next : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
    (hProper : ∀ i, WithTop.IsProper (cost i)) (hLsc : ∀ i, LowerSemicontinuous (cost i))
    (hCostBelow : ∀ i, BddBelow (Set.range (cost i)))
    (hSlices : ∀ i, ReasLib.SliceHasLipschitzGradient (blockSlice coupling i) (L i))
    (hstep : next ∈ blockStep cost coupling L γ old)
    (hold : ∀ i, cost i (old i) < ⊤) (hnext : ∀ i, cost i (next i) < ⊤)
    {a : ℝ} (ha : 0 < a) (hmargin : ∀ i,
      let l := (L i (i.removeNth (mixBlocks old next i.castSucc).ofLp) : ℝ)
      a ≤ (γ i * l - l) / 2) :
    a * ‖next - old‖ ^ 2 ≤
      realBlockEnergy cost coupling old - realBlockEnergy cost coupling next := by
  -- Apply the one-block estimate before summing consecutive drops.
  let e := fun cut ↦ realBlockEnergy cost coupling (mixBlocks old next cut)
  have hcut (i : Fin (q + 1)) : a * ‖next i - old i‖ ^ 2 ≤ e i.castSucc - e i.succ :=
    adjacentSufficientDecrease hProper hLsc hCostBelow hSlices hstep i (hold i) (hnext i) ha
      (hmargin i)
  have hsum := sumCutDecrease hcut
  simpa only [e, mixBlocks_zero, mixBlocks_last] using hsum

/-- The real energies on the finite tail decrease to
a finite level and the full sequence of sweep lengths vanishes. -/
private lemma blockRunEnergyLimit (hγ : ∀ i, 1 < γ i)
    (hProper : ∀ i, WithTop.IsProper (cost i)) (hLsc : ∀ i, LowerSemicontinuous (cost i))
    (hObjectiveBelow : BddBelow (Set.range (PiLp.blockObjective cost coupling)))
    (hCostBelow : ∀ i, BddBelow (Set.range (cost i)))
    (hSlices : ∀ i, ReasLib.SliceHasLipschitzGradient (blockSlice coupling i) (L i))
    (hModuli : ∀ i, NNReal.HasPositiveIntervalBounds (fun k ↦
      L i (i.removeNth (mixBlocks (z k) (z (k + 1)) i.castSucc).ofLp)))
    (hRun : IsBlockRun cost coupling L γ start z) :
    ∃ a C ℓ : ℝ, 0 < a ∧ 0 ≤ C ∧
      (∀ k i, γ i * (L i (i.removeNth (mixBlocks (z k) (z (k + 1)) i.castSucc).ofLp) : ℝ) ≤ C) ∧
      let e := fun k ↦ realBlockEnergy cost coupling (z (k + 1))
      let d := fun k : ℕ ↦ ‖z (k + 1) - z k‖
      (∀ k, a * (d (k + 1)) ^ 2 ≤ e k - e (k + 1)) ∧ (∀ k, ℓ ≤ e k) ∧
        Tendsto e atTop (𝓝 ℓ) ∧ Tendsto d atTop (𝓝 0) := by
  -- Descend only from the first finite iterate and keep the bound on all coefficients.
  obtain ⟨a, C, ha, hC, hcoef⟩ := uniformBlockCoefficients hγ hModuli
  let e := fun k ↦ realBlockEnergy cost coupling (z (k + 1))
  let d := fun k : ℕ ↦ ‖z (k + 1) - z k‖
  have hf := blockRunFinite hProper hRun
  have hdrop (k : ℕ) : a * (d (k + 1)) ^ 2 ≤ e k - e (k + 1) :=
    sweepSufficientDecrease hProper hLsc hCostBelow hSlices (hRun.2 (k + 1)) (hf k) (hf (k + 1)) ha
      (fun i ↦ (hcoef (k + 1) i).1)
  have hanti : Antitone e := antitone_nat_of_succ_le fun k ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdrop k))
  obtain ⟨bound, hb⟩ := hObjectiveBelow
  have hbfin : bound < ⊤ :=
    (hb (Set.mem_range_self (z 1))).trans_lt
      ((coeRealBlockEnergy cost coupling (z 1) (hf 0)) ▸ WithTop.coe_lt_top _)
  have hbelow : BddBelow (Set.range e) := by
    refine ⟨bound.untopD 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    apply WithTop.coe_le_coe.mp
    rw [coeFiniteCost hbfin]
    exact (hb (Set.mem_range_self (z (k + 1)))).trans_eq
      (coeRealBlockEnergy cost coupling _ (hf k)).symm
  let ℓ := ⨅ k, e k
  have he : Tendsto e atTop (𝓝 ℓ) := tendsto_atTop_ciInf hanti hbelow
  refine ⟨a, C, ℓ, ha, hC, fun k i ↦ (hcoef k i).2, hdrop, ciInf_le hbelow, he, ?_⟩
  -- Vanishing energy drops squeeze the squared lengths, including after removing the shift.
  have hd : Tendsto (fun k ↦ (e k - e (k + 1)) / a) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, zero_div] using
      (he.sub (he.comp (tendsto_add_atTop_nat 1))).div_const a
  have hs : Tendsto (fun k ↦ (d (k + 1)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hd (fun k ↦ sq_nonneg _) fun k ↦
      (le_div_iff₀ ha).mpr (mul_comm a ((d (k + 1)) ^ 2) ▸ hdrop k)
  have hroot (k : ℕ) : √((d (k + 1)) ^ 2) = d (k + 1) := Real.sqrt_sq (norm_nonneg _)
  have hsqrt : Tendsto (fun k ↦ √((d (k + 1)) ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hs
  rw [Real.sqrt_zero] at hsqrt
  exact (tendsto_add_atTop_iff_nat 1).mp (hsqrt.congr hroot)

/-- The active proximal model gives a quadratic
support with linear part equal to the scaled step minus the joint gradient coordinate. -/
private lemma sweepCoordinateSupport {old next : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
    (hProper : ∀ i, WithTop.IsProper (cost i)) (hSmooth : Differentiable ℝ coupling)
    (hstep : next ∈ blockStep cost coupling L γ old) (i : Fin (q + 1)) {C : ℝ}
    (hC : γ i * (L i (i.removeNth (mixBlocks old next i.castSucc).ofLp) : ℝ) ≤ C) :
    let before := mixBlocks old next i.castSucc
    let c : ℝ := γ i * L i (i.removeNth before.ofLp)
    let W := c • (old i - next i) - gradient coupling before i
    ∀ u, cost i (next i) + ↑(⟪W, u - next i⟫ - (C / 2) * ‖u - next i‖ ^ 2 : ℝ) ≤ cost i u := by
  -- Use the shifted-center proximal support and increase its quadratic error to `C / 2`.
  let before := mixBlocks old next i.castSucc
  let frozen := i.removeNth before.ofLp
  let c : ℝ := γ i * L i frozen
  obtain ⟨hc, hp⟩ := blockStepAt hstep i
  have hg : gradient (blockSlice coupling i frozen) (old i) = gradient coupling before i := by
    have h : gradient (blockSlice coupling i frozen) (before i) = gradient coupling before i :=
      (PiLp.gradient_apply_blockSlice coupling before i (hSmooth before)).symm
    simpa only [before, mixBlocks_castSucc_apply_self old next i] using h
  rw [hg] at hp
  have hslope : c • ((old i - c⁻¹ • gradient coupling before i) - next i) =
      c • (old i - next i) - gradient coupling before i := by
    rw [sub_right_comm, smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  dsimp only
  intro u
  have hs := (proxQuadraticSupport (hProper i) hp).2 u
  rw [hslope] at hs
  refine (add_le_add_right (WithTop.coe_le_coe.mpr ?_) _).trans hs
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC zero_le_two)
    (sq_nonneg _)) _

/-- A common coordinate bound gives a product norm
bound with factor `√(Fintype.card ι)`. -/
private lemma normLeOfBlockBounds {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ √(Fintype.card ι : ℝ) * r := by
  -- Square the coordinate bounds and use the squared product norm formula.
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hr)).mp
  rw [PiLp.norm_sq_eq_of_L2 E, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
      pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)

/-- The coordinate of a scaled step plus a
gradient difference is bounded by the common coefficient times the sweep length. -/
private lemma sweepResidualCoordinate {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {old next gNew gOld : PiLp 2 E} {c C M : ℝ} (i : ι) (hc : 0 ≤ c) (hC : c ≤ C)
    (hM : ‖gNew - gOld‖ ≤ M * ‖next - old‖) :
    ‖c • (old i - next i) - gOld i + gNew i‖ ≤ (C + M) * ‖next - old‖ := by
  -- Control each of the two summands by a coordinate projection of its product bound.
  have hstep : ‖old i - next i‖ ≤ ‖next - old‖ := by
    rw [norm_sub_rev (old i)]
    exact PiLp.norm_apply_le (next - old) i
  have hg : ‖gNew i - gOld i‖ ≤ M * ‖next - old‖ :=
    (PiLp.norm_apply_le (gNew - gOld) i).trans hM
  rw [sub_add_eq_add_sub, add_sub_assoc, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hg)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul hC hstep (norm_nonneg _) (hc.trans hC)

/-- A legal sweep admits a Fréchet residual with
relative error controlled by the sweep length and the two uniform Lipschitz bounds. -/
private lemma sweepResidualSupport {old next : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))}
    (hProper : ∀ i, WithTop.IsProper (cost i)) (hSmooth : Differentiable ℝ coupling)
    (hstep : next ∈ blockStep cost coupling L γ old) (hnext : ∀ i, cost i (next i) < ⊤)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hu : ∀ i, γ i * (L i (i.removeNth (mixBlocks old next i.castSucc).ofLp) : ℝ) ≤ C)
    (hg : ∀ i : Fin (q + 1),
      ‖gradient coupling next - gradient coupling (mixBlocks old next i.castSucc)‖ ≤
        M * ‖next - old‖) :
    ∃ W : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))),
      (∀ i u, cost i (next i) + ↑(⟪W i, u - next i⟫ - (C / 2) * ‖u - next i‖ ^ 2 : ℝ) ≤ cost i u) ∧
      W + gradient coupling next ∈ Subdifferential.frechet
        (WithBot.some ∘ PiLp.blockObjective cost coupling) next ∧
      ‖W + gradient coupling next‖ ≤ (√((q + 1 : ℕ) : ℝ) * (C + M)) * ‖next - old‖ := by
  -- Assemble the slopes using the same frozen tuple as the proximal model.
  let before := fun i : Fin (q + 1) ↦ mixBlocks old next i.castSucc
  let c : Fin (q + 1) → ℝ := fun i ↦ γ i * L i (i.removeNth (before i).ofLp)
  let W : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))) := WithLp.toLp 2
    (fun i ↦ c i • (old i - next i) - gradient coupling (before i) i)
  have hsupport (i) := sweepCoordinateSupport hProper hSmooth hstep i (hu i)
  refine ⟨W, hsupport, frechetOfBlockSupports (div_nonneg hC zero_le_two) hnext (hSmooth next)
    hsupport, ?_⟩
  -- Estimate the residual on each block before returning to the product norm.
  have hcoord (i : Fin (q + 1)) : ‖(W + gradient coupling next) i‖ ≤ (C + M) * ‖next - old‖ :=
    sweepResidualCoordinate i (blockStepAt hstep i).1.le (hu i) (hg i)
  have hnorm := normLeOfBlockBounds (W + gradient coupling next)
    (mul_nonneg (add_nonneg hC hM) (norm_nonneg _)) hcoord
  simpa only [Fintype.card_fin, mul_assoc] using hnorm

/-- The joint gradient varies by at most a common
multiple of the sweep length from any mixed cut to the next iterate. -/
private lemma blockRunJointBound (hJoint : ReasLib.HasLipschitzGradientOnBounded coupling)
    (hBounded : Bornology.IsBounded (Set.range z)) : ∃ M : NNReal,
    ∀ (k : ℕ) (cut : Fin (q + 2)),
      ‖gradient coupling (z (k + 1)) - gradient coupling (mixBlocks (z k) (z (k + 1)) cut)‖ ≤
        (M : ℝ) * ‖z (k + 1) - z k‖ := by
  -- One ball contains both the iterates and all of their mixed cuts.
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hBounded
  have hn k : ‖z k‖ ≤ B := hB _ (Set.mem_range_self k)
  have hBn : 0 ≤ B := (norm_nonneg (z 0)).trans (hn 0)
  let ball := Metric.closedBall (0 : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) (3 * B)
  obtain ⟨M, _, hM⟩ := ReasLib.HasLipschitzGradientOnBounded.on hJoint
    Metric.isBounded_closedBall (B := ball)
  refine ⟨M, fun k cut ↦ ?_⟩
  have hcut := norm_sub_mixBlocks_le (z k) (z (k + 1)) cut
  have hnext : z (k + 1) ∈ ball := by
    have h : ‖z (k + 1)‖ ≤ 3 * B := by linarith only [hn (k + 1), hBn]
    simpa only [ball, Metric.mem_closedBall, dist_zero_right] using h
  have hmixed : mixBlocks (z k) (z (k + 1)) cut ∈ ball := by
    let m := mixBlocks (z k) (z (k + 1)) cut
    have htri := norm_sub_le (z (k + 1)) (z k)
    have hbound : (‖z (k + 1)‖ + ‖z k‖) + B ≤ 3 * B := by
      linarith only [hn k, hn (k + 1)]
    have hnm : ‖m‖ ≤ 3 * B := calc
      ‖m‖ = ‖m - z (k + 1) + z (k + 1)‖ := congrArg norm (sub_add_cancel m _).symm
      _ ≤ ‖m - z (k + 1)‖ + ‖z (k + 1)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_sub_rev m]
        exact (add_le_add hcut (hn (k + 1))).trans ((add_le_add htri le_rfl).trans hbound)
    simpa only [ball, Metric.mem_closedBall, dist_zero_right] using hnm
  have hg := hM.dist_le_mul _ hnext _ hmixed
  rw [dist_eq_norm, dist_eq_norm] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left hcut M.coe_nonneg)

/-- Addition of extended costs is continuous on
`WithTop ℝ`, since their lifts to `EReal` cannot be bottom. -/
private lemma continuousAtAddCosts (p : WithTop ℝ × WithTop ℝ) :
    ContinuousAt (fun z : WithTop ℝ × WithTop ℝ ↦ z.1 + z.2) p := by
  -- Embed in the extended reals and use continuity away from opposite infinities.
  apply (WithBot.isEmbedding_coe.isInducing.continuousAt_iff).mpr
  have hpair : Continuous (fun z : WithTop ℝ × WithTop ℝ ↦
      ((WithBot.some z.1 : EReal), (WithBot.some z.2 : EReal))) :=
    (WithBot.continuous_coe.comp continuous_fst).prodMk (WithBot.continuous_coe.comp continuous_snd)
  have hadd := EReal.continuousAt_add (p := (WithBot.some p.1, WithBot.some p.2))
    (.inr WithBot.coe_ne_bot) (.inl WithBot.coe_ne_bot)
  exact (hadd.tendsto.comp hpair.continuousAt).congr (fun z ↦ (WithBot.coe_add z.1 z.2).symm)

/-- A finite separable sum of lower semicontinuous
costs plus a continuous coupling is lower semicontinuous. -/
private lemma blockObjectiveLsc {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {f : (i : ι) → E i → WithTop ℝ}
    {H : PiLp 2 E → ℝ} (hf : ∀ i, LowerSemicontinuous (f i)) (hH : Continuous H) :
    LowerSemicontinuous (PiLp.blockObjective f H) := by
  -- Sum the lower semicontinuous coordinate pullbacks and add the continuous cost.
  classical
  have hsum (s : Finset ι) : LowerSemicontinuous (fun x : PiLp 2 E ↦ ∑ i ∈ s, f i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using lowerSemicontinuous_const (z := (0 : WithTop ℝ))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hf i).comp (PiLp.continuous_apply 2 E i)).add' ih fun _ ↦ continuousAtAddCosts _
  have htotal := (hsum Finset.univ).add' (WithTop.continuous_coe.comp hH).lowerSemicontinuous
    (fun _ ↦ continuousAtAddCosts _)
  unfold PiLp.blockObjective
  exact htotal

/-- A lower semicontinuous function at a cluster point
is bounded above by any limit of its values along the approaching sequence. -/
private lemma costLeValueLimit {E : Type*} [TopologicalSpace E]
    {F : E → WithTop ℝ} {p : E} {w : ℕ → E} {ℓ : ℝ}
    (hlsc : LowerSemicontinuousAt F p) (hw : Tendsto w atTop (𝓝 p))
    (he : Tendsto (F ∘ w) atTop (𝓝 (ℓ : WithTop ℝ))) : F p ≤ (ℓ : WithTop ℝ) := by
  -- Every strict lower threshold for the cluster cost is an eventual lower bound.
  by_contra! h
  obtain ⟨r, hr, hp⟩ := exists_between h
  have hr' : r ≤ (ℓ : WithTop ℝ) :=
    ge_of_tendsto he ((hw.eventually (hlsc r hp)).mono fun _ h ↦ h.le)
  exact (not_le_of_gt hr) hr'

/-- Summed quadratic supports compare the real
energies of any two points in the common effective domain. -/
private lemma realEnergySupport {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {f : (i : ι) → E i → WithTop ℝ} {H : PiLp 2 E → ℝ} {x y W : PiLp 2 E} {C : ℝ}
    (hx : ∀ i, f i (x i) < ⊤) (hy : ∀ i, f i (y i) < ⊤)
    (hs : ∀ i u, f i (x i) + ↑(⟪W i, u - x i⟫ - C * ‖u - x i‖ ^ 2 : ℝ) ≤ f i u) :
    realBlockEnergy f H x + (⟪W, y - x⟫ - C * ‖y - x‖ ^ 2 + (H y - H x)) ≤
      realBlockEnergy f H y := by
  -- Convert to real costs on the domain, then add the supports in the product norm.
  have hcoord (i : ι) : (f i (x i)).untopD 0 +
      (⟪W i, y i - x i⟫ - C * ‖y i - x i‖ ^ 2) ≤ (f i (y i)).untopD 0 := by
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, coeFiniteCost (hx i), coeFiniteCost (hy i)]
    exact hs i (y i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hcoord i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [realBlockEnergy, realBlockEnergy, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2 E]
  simp only [PiLp.sub_apply]
  linarith only [hsum]

/-- Along a convergent subsequence with vanishing
residuals, the limiting real energy equals the objective at the cluster point, which is critical. -/
private lemma attentiveClusterOfBlockRun {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {f : (i : ι) → E i → WithTop ℝ} {H : PiLp 2 E → ℝ} {p : PiLp 2 E} {w W : ℕ → PiLp 2 E}
    {C ℓ : ℝ} (hLsc : ∀ i, LowerSemicontinuous (f i)) (hH : ContDiff ℝ 1 H)
    (hw : Tendsto w atTop (𝓝 p)) (hf : ∀ k i, f i (w k i) < ⊤)
    (he : Tendsto (fun k ↦ realBlockEnergy f H (w k)) atTop (𝓝 ℓ))
    (hs : ∀ k i u, f i (w k i) + ↑(⟪W k i, u - w k i⟫ - C * ‖u - w k i‖ ^ 2 : ℝ) ≤ f i u)
    (hF : ∀ k, W k + gradient H (w k) ∈ Subdifferential.frechet
      (WithBot.some ∘ PiLp.blockObjective f H) (w k))
    (hR : Tendsto (fun k ↦ W k + gradient H (w k)) atTop (𝓝 0)) :
    PiLp.blockObjective f H p = (ℓ : WithTop ℝ) ∧
      0 ∈ Subdifferential.limiting (WithBot.some ∘ PiLp.blockObjective f H) p := by
  -- Lower semicontinuity first places the cluster point in the finite domain.
  have hval : Tendsto (PiLp.blockObjective f H ∘ w) atTop (𝓝 (ℓ : WithTop ℝ)) :=
    ((WithTop.continuous_coe.tendsto ℓ).comp he).congr (fun k ↦ coeRealBlockEnergy f H _ (hf k))
  have hlower := costLeValueLimit (blockObjectiveLsc hLsc hH.continuous p) hw hval
  have hpfin := hlower.trans_lt (WithTop.coe_lt_top ℓ)
  have hp : ∀ i, f i (p i) < ⊤ := by
    rw [PiLp.blockObjective_apply, WithTop.add_lt_top, WithTop.sum_lt_top] at hpfin
    exact fun i ↦ hpfin.1 i (Finset.mem_univ i)
  -- The supports at the iterates tested at `p` give the opposite inequality in the limit.
  have hgrad : Continuous (gradient H) :=
    (InnerProductSpace.toDual ℝ (PiLp 2 E)).symm.continuous.comp (hH.continuous_fderiv one_ne_zero)
  have hW : Tendsto W atTop (𝓝 (-gradient H p)) := by
    simpa only [zero_sub, Function.comp_apply, add_sub_cancel_right] using
      hR.sub (hgrad.continuousAt.tendsto.comp hw)
  have hdis : Tendsto (fun k ↦ p - w k) atTop (𝓝 0) := by
    have hp' : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
    simpa only [sub_self] using hp'.sub hw
  have herror : Tendsto (fun k ↦ ⟪W k, p - w k⟫ - C * ‖p - w k‖ ^ 2 + (H p - H (w k)))
      atTop (𝓝 0) := by
    have hh : Tendsto (fun k ↦ H (w k)) atTop (𝓝 (H p)) := (hH.continuous.tendsto p).comp hw
    have hp' : Tendsto (fun _ : ℕ ↦ H p) atTop (𝓝 (H p)) := tendsto_const_nhds
    simpa only [inner_zero_right, norm_zero, zero_pow (Nat.succ_ne_zero 1), mul_zero, sub_zero,
      sub_self, add_zero] using
        ((hW.inner hdis).sub ((hdis.norm.pow 2).const_mul C)).add (hp'.sub hh)
  have hupper := le_of_tendsto' (he.add herror) (fun k ↦ realEnergySupport (hf k) hp (hs k))
  rw [add_zero] at hupper
  have hlevel := le_antisymm hlower
    ((WithTop.coe_le_coe.mpr hupper).trans_eq (coeRealBlockEnergy f H p hp))
  -- The points, values, and residuals converge along the same subsequence.
  refine ⟨hlevel, Subdifferential.mem_limiting_iff.mpr ⟨w, _, hF, hw, ?_, hR⟩⟩
  have hvalLift := (WithBot.continuous_coe.tendsto (ℓ : WithTop ℝ)).comp hval
  change Tendsto _ atTop (𝓝 (WithBot.some (PiLp.blockObjective f H p)))
  rw [hlevel]
  exact hvalLift

/-- A Fréchet subgradient is a limiting
subgradient, with its point and value fixed. -/
private lemma limitingOfFrechet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → EReal} {x v : E} (hv : v ∈ Subdifferential.frechet F x) :
    v ∈ Subdifferential.limiting F x := by
  -- Use constant sequences in the graph characterization.
  exact Subdifferential.mem_limiting_iff.mpr ⟨fun _ ↦ x, fun _ ↦ v, fun _ ↦ hv,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

include hγ hProper hLsc hSmooth hObjectiveBelow hCostBelow hSlices hModuli
  hJoint hRun hBounded hKL in
/-- A bounded cyclic run has finite length on its
finite tail and converges to a limiting critical point of the objective. -/
private lemma blockRunConverges :
    Summable (fun k : ℕ ↦ ‖z (k + 2) - z (k + 1)‖) ∧
      ∃ p, Tendsto z atTop (𝓝 p) ∧
        p ∈ Subdifferential.criticalSet (WithBot.some ∘ PiLp.blockObjective cost coupling) := by
  -- Collect descent, finiteness and the uniform relative-error estimate on the tail.
  obtain ⟨a, C, ℓ, ha, hC, hcoef, hdrop, hlower, he, hd⟩ :=
    blockRunEnergyLimit hγ hProper hLsc hObjectiveBelow hCostBelow hSlices hModuli hRun
  obtain ⟨M, hM⟩ := blockRunJointBound hJoint hBounded
  let w := fun k : ℕ ↦ z (k + 1)
  let d := fun k : ℕ ↦ ‖z (k + 1) - z k‖
  let b := √((q + 1 : ℕ) : ℝ) * (C + M)
  let F := WithBot.some ∘ PiLp.blockObjective cost coupling
  have hf := blockRunFinite hProper hRun
  choose W hsupp hfre hnorm using fun k ↦
    sweepResidualSupport hProper hJoint.1 (hRun.2 k) (hf k) hC M.coe_nonneg (hcoef k)
      (fun i ↦ hM k i.castSucc)
  let v := fun k ↦ W k + gradient coupling (w k)
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hC M.coe_nonneg)
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun k ↦ b * d k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hd.const_mul b
    exact tendsto_const_nhds.squeeze hu (fun k ↦ norm_nonneg (v k)) hnorm
  -- A cluster subsequence is value-attentive by the quadratic supports.
  obtain ⟨p, _, indices, hidx, hp⟩ :=
    tendsto_subseq_of_bounded hBounded (x := w) (fun k ↦ Set.mem_range_self (k + 1))
  have hi := hidx.tendsto_atTop
  obtain ⟨hFp, hcrit⟩ := attentiveClusterOfBlockRun hLsc hSmooth hp
    (fun k ↦ hf (indices k)) (he.comp hi) (fun k ↦ hsupp (indices k))
      (fun k ↦ hfre (indices k)) (hv.comp hi)
  have hpfinite : PiLp.blockObjective cost coupling p < ⊤ := hFp.symm ▸ WithTop.coe_lt_top ℓ
  have hpdom : (Subdifferential.limitingOnDomain (PiLp.blockObjective cost coupling) p).Nonempty :=
    ⟨0, Subdifferential.mem_limitingOnDomain_iff.mpr ⟨hpfinite, hcrit⟩⟩
  obtain ⟨φ, hφ⟩ := KurdykaLojasiewicz.at_iff_exists.mp (hKL.atPoint hpdom)
  -- Apply the KL argument and remove the initial tail shift from the convergence claim.
  have hlevel : F p = (ℓ : EReal) := congrArg WithBot.some hFp
  have hval k : F (w k) = (realBlockEnergy cost coupling (w k) : EReal) :=
    congrArg WithBot.some (coeRealBlockEnergy cost coupling _ (hf k)).symm
  have hstep k : dist (w k) (w (k + 1)) = d (k + 1) := by
    rw [dist_comm, dist_eq_norm]
  have hlim k : v k ∈ Subdifferential.limiting F (w k) := limitingOfFrechet (hfre k)
  obtain ⟨hLength, hConverges⟩ := KurdykaLojasiewicz.finite_length_of_attentive_cluster hidx hp ha hb
    (fun _ ↦ norm_nonneg _) hstep hd he hlower hdrop hval hlevel hlim hnorm hφ
  exact ⟨hLength, p, (tendsto_add_atTop_iff_nat 1).mp hConverges,
    Subdifferential.mem_criticalSet_iff.mpr hcrit⟩

include hBlocks hγ hProper hLsc hSmooth hObjectiveBelow hCostBelow hSlices hModuli
  hJoint hRun hBounded hKL

/-- A bounded cyclic PALM run for a KL objective has summable
step norms, starting with the step from `z 1` to `z 2`. -/
theorem summable_block_step_norm :
    Summable (fun k : ℕ ↦ ‖z (k + 2) - z (k + 1)‖) := by
  -- Take the finite-length component of the shared convergence result.
  exact (blockRunConverges hγ hProper hLsc hSmooth hObjectiveBelow hCostBelow hSlices hModuli
    hJoint hRun hBounded hKL).1

/-- The entire bounded cyclic PALM run converges to a point in
the limiting critical set of the KL objective. -/
theorem tendsto_critical_of_block_run :
    ∃ limit, Filter.Tendsto z Filter.atTop (𝓝 limit) ∧
      limit ∈ Subdifferential.criticalSet (WithBot.some ∘ PiLp.blockObjective cost coupling) := by
  -- The shared proof identifies the limit with a critical cluster point.
  exact (blockRunConverges hγ hProper hLsc hSmooth hObjectiveBelow hCostBelow hSlices hModuli
    hJoint hRun hBounded hKL).2

end

end PALM
