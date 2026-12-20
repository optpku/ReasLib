/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability.Coordinate
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Limits of gradients at differentiability points

For an extended-real function on a finite-dimensional coordinate space,
`gradientLimitVectorsAt` collects limits of coordinate gradients along sequences
of differentiability points converging to a given base point. If base points
and vectors from the closures of their respective gradient-limit sets converge
together, the limiting vector belongs to the closure of the gradient-limit set
at the limiting base point.

If the effective domain is nonempty, the set of supporting slopes is empty
outside it. There it agrees with the sum of the closed convex hull of the
gradient limits and the domain normal cone, since the normal cone is empty.
-/

open scoped Pointwise

@[expose] public section

/-- The set of all Euclidean gradient vectors that arise as limits of gradients at nearby
differentiability points of `f`. -/
noncomputable def gradientLimitVectorsAt {n : Nat} (f : (Fin n → Real) → EReal)
    (x : Fin n → Real) : Set (Fin n → Real) :=
  {g | ∃ xSeq : ℕ → Fin n → Real,
      ∃ hdiff : ∀ i, ERealFunction.CoordinateDifferentiableAt f (xSeq i),
        Filter.Tendsto xSeq Filter.atTop (nhds x) ∧
          Filter.Tendsto (fun i => ERealFunction.coordinateGradientAt (hdiff i)) Filter.atTop (nhds g)}

/-- If a function has a point with value below positive infinity, its coordinate supporting
slopes outside the effective domain agree with the sum of the closed convex hull of its
gradient limits and the coordinate normal cone. Both sets are empty there. -/
theorem ERealFunction.subgradientPreimage_eq_gradientLimitSum_off_domain
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ∃ x₀, f x₀ ≠ ⊤)
    {x : Fin n → Real}
    (hx : x ∉ _root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) =
      closure (convexHull Real (gradientLimitVectorsAt f x)) +
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          normal_cone (_root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f) x) := by
  have hfxTop : f x = ⊤ := by
    -- Off the effective domain of a univ-defined function, the function value must be `⊤`.
    by_contra hfxTop
    apply hx
    rw [effectiveDomain_eq]
    simp [lt_top_iff_ne_top, hfxTop]
  have hsubEmpty : subgradientInequalitySet f x = ∅ := by
    ext xStar
    constructor
    · intro hxStar
      rcases hf with ⟨x0, hx0Top⟩
      have hineq := hxStar x0
      -- Evaluating the subgradient inequality at a finite point contradicts `f x = ⊤`.
      rw [hfxTop, EReal.top_add_coe] at hineq
      have htopLe : (⊤ : EReal) ≤ f x0 := hineq
      exact (hx0Top <| top_le_iff.mp htopLe)
    · intro hxStar
      simp at hxStar
  have hnormalEmpty :
      ((dotProductEquiv Real (Fin n)) ⁻¹'
          normal_cone (_root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f) x) = ∅ := by
    -- The normal cone is empty away from the base set because membership records `x ∈ dom f`.
    ext v
    simp [Set.preimage, mem_normal_cone_iff, hx]
  -- Once the normal-cone term vanishes, the Minkowski sum on the right is empty as well.
  rw [hsubEmpty, hnormalEmpty]
  simp

/-- The closures of the fibers of gradient limits are stable under simultaneous
limits of base points and vectors. -/
theorem ERealConvex.mem_closure_gradientLimits_of_tendsto
    {n : Nat} (f : (Fin n → Real) → EReal)
    {x q : Fin n → Real}
    (xSeq qSeq : ℕ → Fin n → Real)
    (hxSeq_tendsto : Filter.Tendsto xSeq Filter.atTop (nhds x))
    (hqSeq_tendsto : Filter.Tendsto qSeq Filter.atTop (nhds q))
    (hqClosure :
      ∀ i : ℕ, qSeq i ∈ closure (gradientLimitVectorsAt f (xSeq i))) :
    q ∈ closure (gradientLimitVectorsAt f x) := by
  let εSeq : ℕ → Real := fun i ↦ 1 / ((i : Real) + 1)
  have hεpos : ∀ i : ℕ, 0 < εSeq i := by
    intro i
    dsimp [εSeq]
    positivity
  have hApprox :
      ∀ i : ℕ,
        ∃ p : Fin n → Real,
          p ∈ gradientLimitVectorsAt f (xSeq i) ∧ dist p (qSeq i) < εSeq i := by
    intro i
    have hqClosure_i : qSeq i ∈ closure (gradientLimitVectorsAt f (xSeq i)) := hqClosure i
    rw [Metric.mem_closure_iff] at hqClosure_i
    rcases hqClosure_i (εSeq i) (hεpos i) with ⟨p, hp, hpdist⟩
    exact ⟨p, hp, by simpa [dist_comm] using hpdist⟩
  choose p hpMem hpDist using hApprox
  have hεTendsto :
      Filter.Tendsto εSeq Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpSubTendsto :
      Filter.Tendsto (fun i : ℕ ↦ p i - qSeq i) Filter.atTop (nhds 0) := by
    -- The closure approximants `p i` can be chosen so that their error relative to `qSeq i`
    -- decays like `1 / (i + 1)`.
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (fun i ↦ dist_nonneg) ?_ hεTendsto
    intro i
    simpa [dist_eq_norm] using le_of_lt (hpDist i)
  have hpTendsto :
      Filter.Tendsto p Filter.atTop (nhds q) := by
    -- Adding the vanishing error term back to `qSeq i → q` gives `p i → q`.
    have hSumTendsto :
        Filter.Tendsto (fun i : ℕ ↦ (p i - qSeq i) + qSeq i) Filter.atTop (nhds (0 + q)) :=
      hpSubTendsto.add hqSeq_tendsto
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hSumTendsto
  have hpData :
      ∀ i : ℕ,
        ∃ zSeq : ℕ → Fin n → Real,
          ∃ hdiff : ∀ j : ℕ, ERealFunction.CoordinateDifferentiableAt f (zSeq j),
            Filter.Tendsto zSeq Filter.atTop (nhds (xSeq i)) ∧
              Filter.Tendsto (fun j : ℕ ↦ ERealFunction.coordinateGradientAt (hdiff j)) Filter.atTop
                (nhds (p i)) := by
    intro i
    exact hpMem i
  choose zWitness hdiffWitness hzWitnessTendsto hgradWitnessTendsto using hpData
  have hSelect :
      ∀ i : ℕ,
        ∃ j : ℕ,
          dist (zWitness i j) (xSeq i) < εSeq i ∧
            dist (ERealFunction.coordinateGradientAt (hdiffWitness i j)) (p i) < εSeq i := by
    intro i
    have hxNear :
        ∀ᶠ j : ℕ in Filter.atTop, dist (zWitness i j) (xSeq i) < εSeq i := by
      have hdist :
          Filter.Tendsto (fun j : ℕ ↦ dist (zWitness i j) (xSeq i)) Filter.atTop (nhds 0) := by
        simpa using
          (hzWitnessTendsto i).dist
            (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ xSeq i) Filter.atTop
              (nhds (xSeq i)))
      exact hdist.eventually (Iio_mem_nhds (hεpos i))
    have hgradNear :
        ∀ᶠ j : ℕ in Filter.atTop,
          dist (ERealFunction.coordinateGradientAt (hdiffWitness i j)) (p i) < εSeq i := by
      have hdist :
          Filter.Tendsto
            (fun j : ℕ ↦ dist (ERealFunction.coordinateGradientAt (hdiffWitness i j)) (p i))
            Filter.atTop (nhds 0) := by
        simpa using
          (hgradWitnessTendsto i).dist
            (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ p i) Filter.atTop
              (nhds (p i)))
      exact hdist.eventually (Iio_mem_nhds (hεpos i))
    rcases Filter.eventually_atTop.1 hxNear with ⟨Nx, hNx⟩
    rcases Filter.eventually_atTop.1 hgradNear with ⟨Ng, hNg⟩
    refine ⟨max Nx Ng, ?_⟩
    exact ⟨hNx _ (le_max_left _ _), hNg _ (le_max_right _ _)⟩
  choose j hjx hjg using hSelect
  let zSeq : ℕ → Fin n → Real := fun i ↦ zWitness i (j i)
  have hdiff : ∀ i : ℕ, ERealFunction.CoordinateDifferentiableAt f (zSeq i) := by
    intro i
    exact hdiffWitness i (j i)
  have hzClose : ∀ i : ℕ, dist (zSeq i) (xSeq i) < εSeq i := by
    intro i
    simpa [zSeq] using hjx i
  have hGradClose :
      ∀ i : ℕ, dist (ERealFunction.coordinateGradientAt (hdiff i)) (p i) < εSeq i := by
    intro i
    simpa [zSeq] using hjg i
  have hzDistTendsto :
      Filter.Tendsto (fun i : ℕ ↦ dist (zSeq i) x) Filter.atTop (nhds 0) := by
    have hxDistTendsto :
        Filter.Tendsto (fun i : ℕ ↦ dist (xSeq i) x) Filter.atTop (nhds 0) := by
      simpa using
        hxSeq_tendsto.dist
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ x) Filter.atTop (nhds x))
    have hUpper :
        Filter.Tendsto (fun i : ℕ ↦ εSeq i + dist (xSeq i) x) Filter.atTop (nhds 0) := by
      simpa using hεTendsto.add hxDistTendsto
    -- The selected base points stay within `εᵢ` of `xSeq i`, so they converge to `x`.
    refine squeeze_zero (fun i ↦ dist_nonneg) ?_ hUpper
    intro i
    calc
      dist (zSeq i) x ≤ dist (zSeq i) (xSeq i) + dist (xSeq i) x := dist_triangle _ _ _
      _ ≤ εSeq i + dist (xSeq i) x := by
        exact add_le_add (le_of_lt (hzClose i)) le_rfl
  have hzSeqTendsto :
      Filter.Tendsto zSeq Filter.atTop (nhds x) :=
    tendsto_iff_dist_tendsto_zero.2 hzDistTendsto
  have hGradDistTendsto :
      Filter.Tendsto (fun i : ℕ ↦ dist (ERealFunction.coordinateGradientAt (hdiff i)) q) Filter.atTop (nhds 0) := by
    have hpDistTendsto :
        Filter.Tendsto (fun i : ℕ ↦ dist (p i) q) Filter.atTop (nhds 0) := by
      simpa using
        hpTendsto.dist
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ q) Filter.atTop (nhds q))
    have hUpper :
        Filter.Tendsto (fun i : ℕ ↦ εSeq i + dist (p i) q) Filter.atTop (nhds 0) := by
      simpa using hεTendsto.add hpDistTendsto
    -- The selected gradients stay within `εᵢ` of `p i`, so they inherit the limit `q`.
    refine squeeze_zero (fun i ↦ dist_nonneg) ?_ hUpper
    intro i
    calc
      dist (ERealFunction.coordinateGradientAt (hdiff i)) q ≤
          dist (ERealFunction.coordinateGradientAt (hdiff i)) (p i) + dist (p i) q := dist_triangle _ _ _
      _ ≤ εSeq i + dist (p i) q := by
        exact add_le_add (le_of_lt (hGradClose i)) le_rfl
  have hGradTendsto :
      Filter.Tendsto (fun i : ℕ ↦ ERealFunction.coordinateGradientAt (hdiff i)) Filter.atTop (nhds q) :=
    tendsto_iff_dist_tendsto_zero.2 hGradDistTendsto
  have hqMem : q ∈ gradientLimitVectorsAt f x := by
    -- The diagonal sequence now directly witnesses membership in the boundary gradient-limit set.
    exact ⟨zSeq, hdiff, hzSeqTendsto, hGradTendsto⟩
  -- Membership in the set is stronger than the closure statement needed later.
  exact subset_closure hqMem
