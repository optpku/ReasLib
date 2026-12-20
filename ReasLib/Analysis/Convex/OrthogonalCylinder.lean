/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import ReasLib.Analysis.InnerProductSpace.OrthogonalSet
public import ReasLib.Analysis.Convex.RelativeInterior
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Convex.Cone.Span

/-!
# A convex cylinder from a dyadically scaled sequence

The dyadic signed cylinder is the sum of the closed absolutely convex hull of
the vectors `2⁻ⁿ • e n` and its orthogonal complement. In a real Hilbert space,
membership is characterized by orthogonal projection onto the closed span of
the generators, which gives closedness. For an orthonormal sequence, each
`n`th coefficient is bounded in absolute value by `2⁻ⁿ`, so the cylinder has
empty interior. Its generated convex cone is dense in the Hilbert space.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 6.
-/

@[expose] public section

open scoped Pointwise InnerProductSpace Topology

universe u

namespace Set

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The range of the dyadically scaled vectors `(2⁻¹)^n • e n` of a sequence
in a real vector space. Its closed absolutely convex hull is the closed convex hull of the
scaled vectors and their negatives. -/
def dyadicScaledRange (e : ℕ → E) : Set E :=
  Set.range (fun n ↦ ((2 : ℝ)⁻¹ ^ n) • e n)

end

section

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The dyadic signed cylinder is the sum of the closed absolutely convex hull of the
dyadically scaled vectors and the orthogonal set of that hull. The base is the closure of the
convex hull of the signed vectors `± (2⁻¹)^n • e n`. -/
def dyadicSignedCylinder (e : ℕ → 𝓗) : Set 𝓗 :=
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  S + S^⊥

-- Proof sketch: `closedAbsConvexHull ℝ (dyadicScaledRange e)` is absolutely convex, hence convex,
-- and its orthogonal set is the orthogonal complement of a closed subspace, hence convex. The
-- pointwise sum of two convex sets is convex.
/-- The dyadic signed cylinder is convex. -/
theorem dyadicSignedCylinder_convex (e : ℕ → 𝓗) :
    Convex ℝ (dyadicSignedCylinder e) := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  have hS_convex : Convex ℝ S :=
    (absConvex_convexClosedHull (𝕜 := ℝ) (s := dyadicScaledRange e)).2
  have hSorth_convex : Convex ℝ (S^⊥) := by
    -- Replace the orthogonal set by a submodule orthogonal complement.
    rw [orthogonalSet_eq_closedSpan_orthogonal (S := S)]
    exact ((Submodule.span ℝ S).topologicalClosureᗮ).convex
  -- Add the convex hull part and the orthogonal part.
  simpa [dyadicSignedCylinder, S] using hS_convex.add hSorth_convex

/-- The dyadic generating set is nonempty. -/
private lemma dyadicScaledRange_nonempty (e : ℕ → 𝓗) :
    (dyadicScaledRange e).Nonempty :=
  Set.range_nonempty _

/-- The symmetric closed hull of the dyadic generators contains the
origin. -/
private lemma zero_mem_closedAbsConvexHull_dyadicScaledRange (e : ℕ → 𝓗) :
    (0 : 𝓗) ∈ closedAbsConvexHull ℝ (dyadicScaledRange e) := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  have hS_bal : Balanced ℝ S :=
    (absConvex_convexClosedHull (𝕜 := ℝ) (s := dyadicScaledRange e)).1
  have hS_nonempty : S.Nonempty := (dyadicScaledRange_nonempty e).mono subset_closedAbsConvexHull
  -- Balanced nonempty sets always contain the origin.
  exact hS_bal.zero_mem hS_nonempty

-- Proof sketch: `dyadicScaledRange e` is nonempty, so `0` belongs to
-- `closedAbsConvexHull ℝ (dyadicScaledRange e)` by absolute convexity and hence to the cylinder.
/-- The dyadic signed cylinder contains the origin. -/
theorem zero_mem_dyadicSignedCylinder (e : ℕ → 𝓗) :
    (0 : 𝓗) ∈ dyadicSignedCylinder e := by
  have horth_zero : (0 : 𝓗) ∈ (closedAbsConvexHull ℝ (dyadicScaledRange e))^⊥ := by
    rw [mem_orthogonalSet]
    simp
  exact Set.mem_add.mpr ⟨0, zero_mem_closedAbsConvexHull_dyadicScaledRange e,
    0, horth_zero, zero_add 0⟩

/-- The dyadic base hull sits inside the dyadic signed cylinder. -/
private lemma dyadicSignedCylinder_base_hull_subset (e : ℕ → 𝓗) :
    closedAbsConvexHull ℝ (dyadicScaledRange e) ⊆ dyadicSignedCylinder e := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  intro x hx
  have hzero_orth : (0 : 𝓗) ∈ S^⊥ := by
    -- The orthogonal summand always contains the zero vector.
    rw [mem_orthogonalSet]
    intro y hy
    simp
  have hx_add : x ∈ S + S^⊥ := by
    -- Realize a point of the base hull as `x + 0`.
    refine Set.mem_add.mpr ?_
    refine ⟨x, hx, 0, hzero_orth, ?_⟩
    simp
  simpa [dyadicSignedCylinder, S] using hx_add

/-- The dyadic cylinder is symmetric with respect to the origin. -/
lemma dyadicSignedCylinder_eq_neg (e : ℕ → 𝓗) :
    dyadicSignedCylinder e = -dyadicSignedCylinder e := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  have hS_bal : Balanced ℝ S :=
    (absConvex_convexClosedHull (𝕜 := ℝ) (s := dyadicScaledRange e)).1
  ext x
  constructor
  · intro hx
    have hx' : x ∈ S + S^⊥ := by simpa [dyadicSignedCylinder, S] using hx
    rcases hx' with ⟨s, hs, u, hu, hsum⟩
    rw [Set.mem_neg]
    change -x ∈ S + S^⊥
    -- Negate both witnesses inside the symmetric hull and the orthogonal set.
    refine Set.mem_add.mpr ?_
    refine ⟨-s, ?_, -u, ?_, ?_⟩
    · exact hS_bal.neg_mem_iff.mpr hs
    · rw [mem_orthogonalSet] at hu ⊢
      intro y hy
      simpa [inner_neg_right] using congrArg Neg.neg (hu y hy)
    · simpa [add_comm] using congrArg Neg.neg hsum
  · intro hx
    have hx' : -x ∈ S + S^⊥ := by
      rw [Set.mem_neg] at hx
      simpa [dyadicSignedCylinder, S] using hx
    rcases hx' with ⟨s, hs, u, hu, hsum⟩
    change x ∈ S + S^⊥
    refine Set.mem_add.mpr ?_
    refine ⟨-s, ?_, -u, ?_, ?_⟩
    · exact hS_bal.neg_mem_iff.mpr hs
    · rw [mem_orthogonalSet] at hu ⊢
      intro y hy
      simpa [inner_neg_right] using congrArg Neg.neg (hu y hy)
    · simpa [add_comm] using congrArg Neg.neg hsum

/-- The closed absolutely convex hull of the dyadic generators lies in
the slab with coordinate bound `(2⁻¹)^m` in the `e m` direction of an orthonormal sequence. -/
private lemma closedAbsConvexHull_subset_dyadic_inner_slab (e : ℕ → 𝓗)
    (he : Orthonormal ℝ e) (m : ℕ) :
    closedAbsConvexHull ℝ (dyadicScaledRange e) ⊆
      {x : 𝓗 | |⟪x, e m⟫_ℝ| ≤ ((2 : ℝ)⁻¹) ^ m} := by
  let r : ℝ := ((2 : ℝ)⁻¹) ^ m
  let coord := innerSLFlip ℝ (e m)
  have hslab : coord ⁻¹' Metric.closedBall (0 : ℝ) r =
      {x : 𝓗 | |⟪x, e m⟫_ℝ| ≤ ((2 : ℝ)⁻¹) ^ m} := by
    ext x
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      mem_ofPred_eq, coord, innerSLFlip_apply_apply, r]
  rw [← hslab]
  refine closedAbsConvexHull_min ?_ ⟨?_, ?_⟩
    (Metric.isClosed_closedBall.preimage coord.continuous)
  · intro x hx
    obtain ⟨n, rfl⟩ := hx
    rw [hslab]
    change |⟪((2 : ℝ)⁻¹ ^ n) • e n, e m⟫_ℝ| ≤ r
    have hr : 0 ≤ r := by positivity
    rw [real_inner_smul_left]
    by_cases hnm : n = m
    · subst n
      -- On the distinguished generator, the bound is an equality.
      rw [inner_self_eq_one_of_norm_eq_one (he.norm_eq_one m), mul_one, abs_of_nonneg hr]
    · -- Off the distinguished index, the coordinate vanishes.
      rw [he.inner_eq_zero hnm, mul_zero, abs_zero]
      exact hr
  · -- The coordinate functional is linear, so its preimage is balanced.
    rw [balanced_iff_smul_mem]
    intro a ha x hx
    have hx' : ‖coord x‖ ≤ r := by
      simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hx
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hx'
  · exact (convex_closedBall (0 : ℝ) r).linear_preimage coord.toLinearMap

/-- For an orthonormal sequence, every point of the dyadic cylinder has absolute
coordinate at most `(2⁻¹)^m` along `e m`. -/
lemma abs_inner_le_of_mem_dyadicSignedCylinder (e : ℕ → 𝓗) (he : Orthonormal ℝ e)
    {x : 𝓗} (hx : x ∈ dyadicSignedCylinder e) (m : ℕ) :
    |⟪x, e m⟫_ℝ| ≤ ((2 : ℝ)⁻¹) ^ m := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  let V : Submodule ℝ 𝓗 := (Submodule.span ℝ S).topologicalClosure
  rcases hx with ⟨s, hs, u, hu, rfl⟩
  have hs_slab := closedAbsConvexHull_subset_dyadic_inner_slab e he m hs
  have huV : u ∈ Vᗮ := by
    -- Replace the set-level orthogonality condition by orthogonality to the closed span.
    simpa [V, S, orthogonalSet_eq_closedSpan_orthogonal (S := S)] using hu
  have heV : e m ∈ V := by
    have hscaled : ((2 : ℝ)⁻¹ ^ m) • e m ∈ S :=
      subset_closedAbsConvexHull (by exact ⟨m, rfl⟩)
    have hspan : ((2 : ℝ)⁻¹ ^ m) • e m ∈ Submodule.span ℝ S :=
      Submodule.subset_span hscaled
    have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hsmul : (2 : ℝ) ^ m • (((2 : ℝ)⁻¹ ^ m) • e m) ∈ Submodule.span ℝ S :=
      (Submodule.span ℝ S).smul_mem ((2 : ℝ) ^ m) hspan
    have hmul : (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m) = 1 := by
      rw [inv_pow, mul_inv_cancel₀ hpow_ne]
    have hem_span : e m ∈ Submodule.span ℝ S := by
      -- Rescale the dyadic generator back to `e m`.
      simpa [smul_smul, hmul] using hsmul
    exact (Submodule.span ℝ S).le_topologicalClosure hem_span
  have hu_zero : ⟪u, e m⟫_ℝ = 0 := by
    exact inner_eq_zero_symm.mp <| (V.mem_orthogonal u).mp huV (e m) heV
  -- The orthogonal summand contributes no coordinate in the `e m` direction.
  calc
    |⟪s + u, e m⟫_ℝ| = |⟪s, e m⟫_ℝ + ⟪u, e m⟫_ℝ| := by rw [inner_add_left]
    _ = |⟪s, e m⟫_ℝ| := by rw [hu_zero, add_zero]
    _ ≤ ((2 : ℝ)⁻¹) ^ m := hs_slab

end

section

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- In a complete space, a point is in the dyadic cylinder exactly when its orthogonal
projection onto the closed span of the base hull belongs to that hull. -/
lemma dyadicSignedCylinder_mem_iff_starProjection_mem (e : ℕ → 𝓗) (x : 𝓗) :
    let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
    let V : Submodule ℝ 𝓗 := (Submodule.span ℝ S).topologicalClosure
    x ∈ dyadicSignedCylinder e ↔ V.starProjection x ∈ S := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  change x ∈ S + S^⊥ ↔ (Submodule.span ℝ S).topologicalClosure.starProjection x ∈ S
  simp only [add_orthogonalSet_eq_preimage_starProjection S, Set.mem_preimage]

-- Proof sketch: let `S := closedAbsConvexHull ℝ (dyadicScaledRange e)` and
-- `V := (Submodule.span ℝ S).topologicalClosure`. The set `S` is closed by definition and lies in
-- `V`, while `S^⊥` agrees with `Vᗮ`. The Hilbert-space decomposition along the closed subspace `V`
-- identifies `dyadicSignedCylinder e = S + Vᗮ` with the preimage of `S` under the continuous
-- projection onto `V`, so the cylinder is closed.
/-- The dyadic signed cylinder is closed in a complete real inner product space. -/
theorem dyadicSignedCylinder_isClosed (e : ℕ → 𝓗) :
    IsClosed (dyadicSignedCylinder e) := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  change IsClosed (S + S^⊥)
  rw [add_orthogonalSet_eq_preimage_starProjection S]
  exact isClosed_closedAbsConvexHull.preimage
    (Submodule.span ℝ S).topologicalClosure.starProjection.continuous

end

section

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

-- Proof sketch: if `0` were in the interior, testing a small ball around `0` against the
-- orthonormal direction `e m` would force every interior radius to be bounded above by `2^{-m}` for
-- all `m`, which is impossible. Since the cylinder is symmetric and convex, any nonempty interior
-- would contain `0`, so the whole interior must be empty.
/-- The dyadic signed cylinder of an orthonormal sequence has empty interior. -/
theorem interior_dyadicSignedCylinder_eq_empty (e : ℕ → 𝓗)
    (he : Orthonormal ℝ e) :
    interior (dyadicSignedCylinder e) = (∅ : Set 𝓗) := by
  have hC_convex : Convex ℝ (dyadicSignedCylinder e) := dyadicSignedCylinder_convex e
  have h0_not_int : (0 : 𝓗) ∉ interior (dyadicSignedCylinder e) := by
    intro h0_int
    have hmem : interior (dyadicSignedCylinder e) ∈ nhds (0 : 𝓗) :=
      isOpen_interior.mem_nhds h0_int
    rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε_pos, hball⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ((2 : ℝ)⁻¹) ^ m < ε / 2 := by
      -- Choose a dyadic scale smaller than the interior radius.
      exact exists_pow_lt_of_lt_one (by positivity) (by norm_num : ((2 : ℝ)⁻¹) < 1)
    have hscaled_ball : (ε / 2) • e m ∈ Metric.ball (0 : 𝓗) ε := by
      -- The norm of the scaled orthonormal vector is exactly the scaling factor.
      have hhalf_lt : ε / 2 < ε := by linarith
      have hhalf_nonneg : 0 ≤ ε / 2 := by positivity
      simpa only [Metric.mem_ball, dist_zero_right, norm_smul, he.norm_eq_one m,
        Real.norm_of_nonneg hhalf_nonneg, mul_one] using hhalf_lt
    have hscaled_mem : (ε / 2) • e m ∈ dyadicSignedCylinder e :=
      interior_subset (hball hscaled_ball)
    have hbound :=
      abs_inner_le_of_mem_dyadicSignedCylinder e he hscaled_mem m
    have habs :
        |⟪(ε / 2) • e m, e m⟫_ℝ| = ε / 2 := by
      have hhalf_pos : 0 < ε / 2 := by positivity
      have hinner : ⟪(ε / 2) • e m, e m⟫_ℝ = ε / 2 := by
        rw [real_inner_smul_left, inner_self_eq_one_of_norm_eq_one (he.norm_eq_one m), mul_one]
      rw [hinner, abs_of_pos hhalf_pos]
    have hle : ε / 2 ≤ ((2 : ℝ)⁻¹) ^ m := by
      simpa [habs] using hbound
    exact (not_lt_of_ge hle) hm
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx_mem : x ∈ dyadicSignedCylinder e := interior_subset hx
  have hx_neg : -x ∈ dyadicSignedCylinder e := by
    rw [dyadicSignedCylinder_eq_neg e, Set.mem_neg]
    simpa using hx_mem
  have hmid :
      (1 / 2 : ℝ) • (-x) + (1 / 2 : ℝ) • x ∈ interior (dyadicSignedCylinder e) := by
    -- Any nonempty interior of this symmetric convex set would force `0` into the interior.
    exact hC_convex.combo_self_interior_mem_interior hx_neg hx
      (by positivity) (by positivity) (by norm_num)
  have hzero :
      (1 / 2 : ℝ) • (-x) + (1 / 2 : ℝ) • x = (0 : 𝓗) := by
    simp [smul_neg]
  exact h0_not_int (hzero ▸ hmid)

/-- The orthogonal complement of the closed span of the dyadic base hull
already lies in the dyadic signed cylinder. -/
private lemma dyadicSignedCylinder_closed_span_orthogonal_subset (e : ℕ → 𝓗)
    [CompleteSpace 𝓗] :
    (((Submodule.span ℝ (closedAbsConvexHull ℝ (dyadicScaledRange e))).topologicalClosure)ᗮ :
      Set 𝓗) ⊆ dyadicSignedCylinder e := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  let V : Submodule ℝ 𝓗 := (Submodule.span ℝ S).topologicalClosure
  intro x hx
  have hzero : (0 : 𝓗) ∈ S := zero_mem_closedAbsConvexHull_dyadicScaledRange e
  have hx_orth : x ∈ S^⊥ := by
    -- Replace orthogonality to the closed span by orthogonality to the original set.
    simpa [V, S, orthogonalSet_eq_closedSpan_orthogonal (S := S)] using hx
  have hx_add : x ∈ S + S^⊥ := by
    -- Rebuild `x` as `0 + x`, with the first summand in the base hull.
    refine Set.mem_add.mpr ?_
    refine ⟨0, hzero, x, hx_orth, ?_⟩
    simp
  simpa [dyadicSignedCylinder, S] using hx_add

/-- The closed linear span of the dyadic signed cylinder is the whole
Hilbert space. -/
private lemma dyadicSignedCylinder_span_closure_eq_top (e : ℕ → 𝓗)
    [CompleteSpace 𝓗] :
    ((Submodule.span ℝ (dyadicSignedCylinder e)).topologicalClosure : Submodule ℝ 𝓗) = ⊤ := by
  let S : Set 𝓗 := closedAbsConvexHull ℝ (dyadicScaledRange e)
  let V : Submodule ℝ 𝓗 := (Submodule.span ℝ S).topologicalClosure
  let C : Set 𝓗 := dyadicSignedCylinder e
  let W : Submodule ℝ 𝓗 := (Submodule.span ℝ C).topologicalClosure
  have hbase_subset : S ⊆ C := by
    simpa [S, C] using dyadicSignedCylinder_base_hull_subset (e := e)
  have horth_subset : (Vᗮ : Set 𝓗) ⊆ C := by
    simpa [S, V, C] using dyadicSignedCylinder_closed_span_orthogonal_subset (e := e)
  have hV_le_W : V ≤ W := by
    -- The cylinder contains the base hull, so its closed span contains the closed span of the hull.
    have hspan : Submodule.span ℝ S ≤ Submodule.span ℝ C :=
      Submodule.span_mono hbase_subset
    exact Submodule.topologicalClosure_mono hspan
  have hVorth_le_W : Vᗮ ≤ W := by
    intro x hx
    have hxC : x ∈ C := horth_subset hx
    have hx_span : x ∈ Submodule.span ℝ C := Submodule.subset_span hxC
    exact (Submodule.span ℝ C).le_topologicalClosure hx_span
  have hsup_top : V ⊔ Vᗮ = ⊤ := by
    -- Closed subspaces of a Hilbert space admit orthogonal decomposition.
    simpa using (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := V))
  have htop_le : ⊤ ≤ W := by
    calc
      ⊤ = V ⊔ Vᗮ := hsup_top.symm
      _ ≤ W := sup_le hV_le_W hVorth_le_W
  exact le_antisymm le_top htop_le

/-- Symmetry reduces the cone generated by the dyadic signed cylinder
to its linear span. -/
private lemma dyadicSignedCylinder_cone_eq_span (e : ℕ → 𝓗) :
    Set.cone (dyadicSignedCylinder e) = (Submodule.span ℝ (dyadicSignedCylinder e) : Set 𝓗) := by
  exact ConvexCone.coe_hull_eq_span_of_eq_neg ⟨0, zero_mem_dyadicSignedCylinder e⟩
    (dyadicSignedCylinder_convex e) (dyadicSignedCylinder_eq_neg e)

-- Proof sketch: each generator `2^{-n} e n` belongs to
-- `closedAbsConvexHull ℝ (dyadicScaledRange e)`, and balancedness supplies the opposite signs, so
-- positive scalar multiples of the orthonormal sequence lie in `Set.cone (dyadicSignedCylinder e)`.
-- Together with the orthogonal directions already present in the cylinder, this yields a dense
-- linear span, forcing the closure of the conical hull to be all of `𝓗`.
/-- In a complete real inner product space, the convex-cone hull of the dyadic signed
cylinder of an orthonormal sequence is dense. -/
theorem closure_cone_dyadicSignedCylinder_eq_univ (e : ℕ → 𝓗)
    [CompleteSpace 𝓗] (he : Orthonormal ℝ e) :
    closure (Set.cone (dyadicSignedCylinder e)) = (univ : Set 𝓗) := by
  have _ : Orthonormal ℝ e := he
  -- The base hull and its orthogonal complement together have dense linear span.
  have hspan_top :
      ((Submodule.span ℝ (dyadicSignedCylinder e)).topologicalClosure : Submodule ℝ 𝓗) = ⊤ :=
    dyadicSignedCylinder_span_closure_eq_top (e := e)
  -- Rewrite the cone as the linear span of the symmetric cylinder, then close that submodule.
  calc
    closure (Set.cone (dyadicSignedCylinder e))
        = closure ((Submodule.span ℝ (dyadicSignedCylinder e) : Set 𝓗)) := by
            rw [dyadicSignedCylinder_cone_eq_span (e := e)]
    _ = (((Submodule.span ℝ (dyadicSignedCylinder e)).topologicalClosure : Submodule ℝ 𝓗) :
          Set 𝓗) := by
            rw [← Submodule.topologicalClosure_coe]
    _ = (univ : Set 𝓗) := by
          rw [hspan_top]
          simp

end

end Set
