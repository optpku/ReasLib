/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Suwan Wu, Yunxi Duan
-/

module

public import ReasLib.Analysis.Convex.FiniteCombination
public import ReasLib.Analysis.Convex.NormalCone.InnerProduct
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.AffineSubspace
import ReasLib.Analysis.Convex.TangentCone.Polar

/-!
# Supporting hyperplanes and support points

Intersecting a convex hull with a supporting hyperplane gives the convex hull
of the generating points on the hyperplane. The points where a continuous
linear functional attains its upper bound form an exposed set.

In real inner product spaces, a support point admits a nonzero normal and lies
on the frontier. Support points exhaust the frontier of a closed convex set
in the Hilbert-space cases treated here, including finite dimension. For
finite-dimensional convex sets, the module also characterizes when a convex
subset lies in a nontrivial supporting hyperplane and when a point lies on the
relative frontier.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 7.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 11.
-/

public section

open scoped BigOperators

/-- The convex hull of the points of `A` on a linear-functional level set is contained
in the intersection of the convex hull of `A` with that level set. -/
lemma convexHull_subset_inter_hyperplane_of_subset
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Set E)
    (gamma : E →ₗ[ℝ] ℝ)
    (gamma0 : ℝ) :
    convexHull ℝ (A ∩ gamma ⁻¹' {gamma0}) ⊆ convexHull ℝ A ∩ gamma ⁻¹' {gamma0} := by
  -- The target slice is convex and already contains every generator from `A ∩ H`.
  refine convexHull_min ?_ ?_
  · intro x hx
    exact ⟨subset_convexHull ℝ A hx.1, hx.2⟩
  · exact (convex_convexHull ℝ A).inter ((convex_singleton gamma0).linear_preimage gamma)

/-- If points of `A` lie below a linear-functional bound and a normalized nonnegative
weighted sum lies on the boundary, every support point with nonzero weight belongs to the
boundary slice of `A`. -/
lemma support_mem_hyperplane_of_centerMass_eq
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*}
    (A : Set E)
    (gamma : E →ₗ[ℝ] ℝ)
    (gamma0 : ℝ)
    (hA : A ⊆ gamma ⁻¹' Set.Iic gamma0)
    (t : Finset ι)
    (w : ι → ℝ)
    (z : ι → E)
    (x : E)
    (hw₀ : ∀ i ∈ t, 0 ≤ w i)
    (hw₁ : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, z i ∈ A)
    (hx : ∑ i ∈ t, w i • z i = x)
    (hxH : gamma x = gamma0) :
    ∀ i ∈ {i ∈ t | w i ≠ 0}, z i ∈ A ∩ gamma ⁻¹' {gamma0} := by
  classical
  -- Applying `gamma` to the weighted-sum equality turns the geometric claim into a scalar one.
  have hle : ∀ i ∈ t, gamma (z i) ≤ gamma0 := by
    intro i hi
    simpa using hA (hz i hi)
  have hgamma_sum : ∑ i ∈ t, w i * gamma (z i) = gamma0 := by
    have hx_gamma : gamma (∑ i ∈ t, w i • z i) = gamma0 := by
      simpa [hx] using hxH
    simpa using hx_gamma
  have hboundary :
      ∀ i ∈ t, w i ≠ 0 → gamma (z i) = gamma0 :=
    eq_of_weighted_sum_eq_of_nonneg_of_le t w (fun i ↦ gamma (z i)) gamma0 hw₀ hw₁ hle hgamma_sum
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨hit, hwi⟩
  -- Positive-weight support points stay in `A`, and the scalar equality forces them onto `H`.
  refine ⟨hz i hit, ?_⟩
  simp [hboundary i hit hwi]

private theorem convexHull_inter_hyperplane_eq_of_addCommGroup
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E)
    (gamma : E →ₗ[ℝ] ℝ)
    (gamma0 : ℝ)
    (hA : A ⊆ gamma ⁻¹' Set.Iic gamma0) :
    convexHull ℝ A ∩ gamma ⁻¹' {gamma0} =
      convexHull ℝ (A ∩ gamma ⁻¹' {gamma0}) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases hx with ⟨hxHull, hxH⟩
    -- Rewrite the ambient convex-hull membership as a finite center-of-mass witness.
    rw [_root_.convexHull_eq] at hxHull ⊢
    rcases hxHull with ⟨ι, t, w, z, hw₀, hw₁, hz, hcenter⟩
    refine ⟨ι, {i ∈ t | w i ≠ 0}, w, z, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hw₀ i (Finset.mem_filter.mp hi).1
    · -- Filtering away zero weights preserves the barycentric normalization.
      rw [Finset.sum_filter_ne_zero]
      exact hw₁
    · -- The textbook equality case shows every positive-weight support point lies on `H`.
      have hx_eq : gamma x = gamma0 := by
        simpa using hxH
      have hsum_eq : ∑ i ∈ t, w i • z i = x := by
        calc
          ∑ i ∈ t, w i • z i = t.centerMass w z := by
            rw [← t.centerMass_eq_of_sum_1 (w := w) (z := z) hw₁]
          _ = x := hcenter
      exact support_mem_hyperplane_of_centerMass_eq A gamma gamma0 hA t w z x hw₀ hw₁ hz hsum_eq
        hx_eq
    · -- Filtering away zero weights does not change the center of mass.
      calc
        {i ∈ t | w i ≠ 0}.centerMass w z = t.centerMass w z := by
          simpa using (Finset.centerMass_filter_ne_zero (t := t) (w := w) (z := z))
        _ = x := hcenter
  · -- The easy direction is the general convex-hull inclusion from the boundary subset.
    exact convexHull_subset_inter_hyperplane_of_subset A gamma gamma0

/-- If every point of `A` lies in the closed halfspace `gamma ⁻¹' Set.Iic gamma0`,
then the boundary slice of its convex hull is the convex hull of its boundary slice. -/
theorem convexHull_inter_hyperplane_eq
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Set E)
    (gamma : E →ₗ[ℝ] ℝ)
    (gamma0 : ℝ)
    (hA : A ⊆ gamma ⁻¹' Set.Iic gamma0) :
    convexHull ℝ A ∩ gamma ⁻¹' {gamma0} =
      convexHull ℝ (A ∩ gamma ⁻¹' {gamma0}) := by
  exact @convexHull_inter_hyperplane_eq_of_addCommGroup E
    (Module.addCommMonoidToAddCommGroup ℝ) _ A gamma gamma0 hA

/-- If a continuous real linear functional attains an upper bound on a set, the points at
that level form its exposed maximizer set. -/
lemma ContinuousLinearMap.eq_set_eq_toExposed_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} {l : StrongDual ℝ E} {β : ℝ} {x₀ : E}
    (hvalid : ∀ x ∈ P, l x ≤ β)
    (hx₀P : x₀ ∈ P) (hx₀ : l x₀ = β) :
    {x : E | x ∈ P ∧ l x = β} = l.toExposed P := by
  ext x
  constructor
  · rintro ⟨hxP, hxEq⟩
    -- Equality points maximize `l` because the inequality is valid on all of `P`.
    refine ⟨hxP, fun y hyP ↦ ?_⟩
    calc
      l y ≤ β := hvalid y hyP
      _ = l x := by simp [hxEq]
  · intro hx
    -- Any maximizer must attain the same value as the witness `x₀` where the bound is sharp.
    refine ⟨hx.1, ?_⟩
    have hx₀_le : l x₀ ≤ l x := hx.2 x₀ hx₀P
    have hx_le : l x ≤ l x₀ := by
      calc
        l x ≤ β := hvalid x hx.1
        _ = l x₀ := hx₀.symm
    have hx_eq : l x = l x₀ := le_antisymm hx_le hx₀_le
    simpa [hx₀] using hx_eq

namespace Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The support points of `C` are the points of `C` where the inner-product functional
`x ↦ inner ℝ x u` attains its extended-real supremum for some nonzero direction `u`. -/
@[expose] noncomputable def supportPoints (C : Set H) : Set H :=
  {x : H | x ∈ C ∧ ∃ u : H, u ≠ 0 ∧
    SupportFunction.support_function_primal C u ≤ (inner ℝ x u : EReal)}

scoped notation "spts" => Set.supportPoints

/-- A point is a support point of `C` exactly when it belongs to `C` and its inner product
with some nonzero direction is at least the support function in that direction. -/
theorem mem_supportPoints_iff {C : Set H} {x : H} :
    x ∈ spts C ↔ x ∈ C ∧ ∃ u : H, u ≠ 0 ∧
      SupportFunction.support_function_primal C u ≤ (inner ℝ x u : EReal) := by
  rfl

open scoped InnerProductSpace in
/-- A point of `C` is a support point exactly when it admits a nonzero direction whose
inner product with each displacement from the point to a point of `C` is nonpositive. -/
theorem mem_supportPoints_iff_exists_nonzero_inner_sub_right_nonpos {C : Set H} {x : H} :
    x ∈ supportPoints C ↔ x ∈ C ∧ ∃ u : H, u ≠ 0 ∧ ∀ y ∈ C, ⟪y - x, u⟫_ℝ ≤ 0 := by
  simp only [mem_supportPoints_iff,
    SupportFunction.support_function_primal_le_inner_iff_sub_singleton_nonpos,
    SupportFunction.support_function_primal_sub_singleton_le_zero_iff]

open scoped InnerProductSpace in
/-- Every support point of a set in a real inner product space lies on its ambient frontier. -/
theorem supportPoints_subset_frontier {C : Set H} : supportPoints C ⊆ frontier C := by
  intro x hx
  obtain ⟨hxC, u, hu, hsupport⟩ :=
    mem_supportPoints_iff_exists_nonzero_inner_sub_right_nonpos.mp hx
  rw [mem_frontier_iff_notMem_interior hxC]
  intro hx_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  -- A short step in the support direction stays in the set.
  let t : ℝ := ε / 2 / ‖u‖
  have ht : 0 < t := div_pos (half_pos hε) hu_pos
  have hstep : x + t • u ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    dsimp [t]
    rw [div_mul_cancel₀ _ hu_pos.ne']
    exact half_lt_self hε
  have hnonpos := hsupport (x + t • u) (hball hstep)
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonpos
  exact (not_lt_of_ge hnonpos) (mul_pos ht (pow_pos hu_pos 2))

/-- Every support point of `C` belongs to `C`. -/
theorem supportPoints_subset {C : Set H} : spts C ⊆ C := by
  intro x hx
  exact (mem_supportPoints_iff.mp hx).1

/-- If `C ⊆ D`, every support point of `D` that lies in `C` is a support point of `C`. -/
theorem inter_supportPoints_subset_of_subset (C D : Set H) (hCD : C ⊆ D) :
    C ∩ spts D ⊆ spts C := by
  intro x hx
  rcases hx with ⟨hxC, hxD⟩
  rw [mem_supportPoints_iff] at hxD ⊢
  rcases hxD with ⟨_, u, hu₀, hu⟩
  -- The same nonzero direction supports `C` by monotonicity of the support function.
  exact ⟨hxC, u, hu₀, (SupportFunction.support_function_primal_mono hCD u).trans hu⟩

/-- The support points of `C` are exactly the points of `C` that are support points of its
closure. -/
theorem supportPoints_eq_inter_supportPoints_closure (C : Set H) :
    spts C = C ∩ spts (closure C) := by
  ext x
  constructor
  · intro hx
    rcases mem_supportPoints_iff.mp hx with ⟨hxC, u, hu₀, hu⟩
    refine ⟨hxC, mem_supportPoints_iff.mpr ⟨subset_closure hxC, u, hu₀, ?_⟩⟩
    -- Continuity preserves the support value in the same direction on the closure.
    simpa only [SupportFunction.support_function_closure_apply] using hu
  · intro hx
    exact inter_supportPoints_subset_of_subset C (closure C) subset_closure hx

open scoped Pointwise

/-- The support points of `C` are exactly the points of `C` whose normal cone contains a
nonzero vector. -/
theorem supportPoints_eq_setOf_mem_and_nontrivial_normalCone (C : Set H) :
    spts C = {x ∈ C | normalCone C x \ ({0} : Set H) ≠ ∅} := by
  ext x
  constructor
  · intro hx
    rw [mem_supportPoints_iff] at hx
    rcases hx with ⟨hxC, u, hu_ne, hsupport⟩
    -- Turn the support-point witness into a nonzero vector in the punctured normal cone.
    refine ⟨hxC, ?_⟩
    rw [normalCone_diff_singleton_ne_empty_iff hxC]
    refine ⟨u, hu_ne, ?_⟩
    exact
      (SupportFunction.support_function_primal_le_inner_iff_sub_singleton_nonpos).1 hsupport
  · rintro ⟨hxC, hnormal⟩
    rw [mem_supportPoints_iff]
    -- Unpack the punctured normal cone into a nonzero direction with a translated support bound.
    rw [normalCone_diff_singleton_ne_empty_iff hxC] at hnormal
    rcases hnormal with ⟨u, hu_ne, hu_normal⟩
    refine ⟨hxC, u, hu_ne, ?_⟩
    exact
      (SupportFunction.support_function_primal_le_inner_iff_sub_singleton_nonpos).2 hu_normal

/-- Outside `C`, the normal cone is empty, so removing zero still gives the empty set. -/
private lemma normalCone_diff_singleton_eq_empty_of_not_mem {C : Set H} {x : H} (hx : x ∉ C) :
    normalCone C x \ ({0} : Set H) = ∅ := by
  -- Rewrite the normal cone away from `C` and simplify the set difference.
  ext u
  simp [normalCone_of_not_mem hx]

/-- The support points of `C` are precisely the ambient points whose normal cone contains
a nonzero vector. Such a normal direction forces the point to belong to `C`. -/
theorem supportPoints_eq_setOf_nontrivial_normalCone (C : Set H) :
    spts C = {x : H | normalCone C x \ ({0} : Set H) ≠ ∅} := by
  ext x
  constructor
  · intro hx
    -- The first description already records the punctured normal-cone nonemptiness.
    rw [supportPoints_eq_setOf_mem_and_nontrivial_normalCone] at hx
    exact hx.2
  · intro hx
    by_cases hxC : x ∈ C
    · -- On `C`, the previous theorem immediately supplies the desired support-point membership.
      rw [supportPoints_eq_setOf_mem_and_nontrivial_normalCone]
      exact ⟨hxC, hx⟩
    · -- Away from `C`, the punctured normal cone is empty, so the assumed witness is impossible.
      have hempty :
          normalCone C x \ ({0} : Set H) = ∅ :=
        normalCone_diff_singleton_eq_empty_of_not_mem (C := C) (x := x) hxC
      exact False.elim (hx hempty)

end Set

namespace Convex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every frontier point of a convex set `C` with nonempty interior in a real Hilbert space
is a support point of its closure. -/
theorem frontier_subset_supportPoints_closure {C : Set H} (hC : Convex ℝ C)
    (hC_int : (interior C).Nonempty) : frontier C ⊆ Set.supportPoints (closure C) := by
  intro x hx
  have hx_closure : x ∈ closure C := hx.1
  have hinterior := hC.interior_closure_eq_interior_of_nonempty_interior hC_int
  have hclosure_int : (interior (closure C)).Nonempty := by
    rw [hinterior]
    exact hC_int
  have hx_not_interior : x ∉ interior (closure C) := by
    rw [hinterior]
    exact hx.2
  have hzero : (0 : H) ∈ Set.normalCone (closure C) x := by
    refine Set.mem_normalCone_iff.mpr ⟨hx_closure, ?_⟩
    simp
  rw [Set.supportPoints_eq_setOf_nontrivial_normalCone]
  change Set.normalCone (closure C) x \ ({0} : Set H) ≠ ∅
  intro hdiff
  apply hx_not_interior
  apply (Set.mem_interior_iff_normalCone_eq_singleton_zero_of_convex hC.closure
    hclosure_int hx_closure).2
  exact Set.Subset.antisymm (Set.sdiff_eq_empty.mp hdiff) (Set.singleton_subset_iff.mpr hzero)

/-- A frontier point that belongs to a convex set `C` with nonempty interior in a real
Hilbert space is a support point of `C`. The supporting direction for its closure also
supports `C`. -/
theorem inter_frontier_subset_supportPoints {C : Set H} (hC : Convex ℝ C)
    (hC_int : (interior C).Nonempty) : C ∩ frontier C ⊆ Set.supportPoints C := by
  intro x hx
  exact Set.inter_supportPoints_subset_of_subset C (closure C) subset_closure
    ⟨hx.1, hC.frontier_subset_supportPoints_closure hC_int hx.2⟩

end Convex

namespace Set

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma normalCone_diff_singleton_nonempty_of_mem {C : Set H} {x : H} (hx : x ∈ C)
    (hN_ne : normalCone C x ≠ ({0} : Set H)) :
    normalCone C x \ ({0} : Set H) ≠ ∅ := by
  have hzero : (0 : H) ∈ normalCone C x := by
    refine mem_normalCone_iff.mpr ⟨hx, ?_⟩
    simp
  intro hdiff
  exact hN_ne (Subset.antisymm (sdiff_eq_empty.mp hdiff) (singleton_subset_iff.mpr hzero))

/-- The support points of a closed convex set with nonempty interior in a real Hilbert
space are exactly its frontier. -/
theorem supportPoints_eq_frontier_of_closed_convex_nonempty_interior {C : Set H}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty) :
    spts C = frontier C := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hxC : x ∈ C := supportPoints_subset hx
    rw [supportPoints_eq_setOf_nontrivial_normalCone] at hx
    change normalCone C x \ ({0} : Set H) ≠ ∅ at hx
    refine ⟨subset_closure hxC, ?_⟩
    intro hx_int
    have hNx := (mem_interior_iff_normalCone_eq_singleton_zero_of_convex
      hC_convex hC_int_nonempty hxC).mp hx_int
    exact hx (by rw [hNx, sdiff_self])
  · intro x hx
    have hxC : x ∈ C := by
      simpa only [hC_closed.closure_eq] using hx.1
    exact hC_convex.inter_frontier_subset_supportPoints hC_int_nonempty ⟨hxC, hx⟩

/-- The support points of a closed affine subspace of a real Hilbert space are exactly
its frontier in the ambient space. -/
theorem supportPoints_eq_frontier_of_closed_affineSubspace {C : Set H}
    {A : AffineSubspace ℝ H} (hC_closed : IsClosed C)
    (hCA : C = (A : Set H)) :
    spts C = frontier C := by
  rcases eq_or_ne A ⊥ with hA_bot | hA_ne_bot
  · have hC_empty : C = ∅ := by simpa [hA_bot] using hCA
    simp [supportPoints, hC_empty, frontier]
  · rcases eq_or_ne A ⊤ with hA_top | hA_ne_top
    · have hC_univ : C = univ := by simpa [hA_top] using hCA
      have hconvex : Convex ℝ C := by simpa [hC_univ] using convex_univ
      have hC_int_nonempty : (interior C).Nonempty := by
        simp [hC_univ]
      exact supportPoints_eq_frontier_of_closed_convex_nonempty_interior
        hC_closed hconvex hC_int_nonempty
    · have hA_nonempty : (A : Set H).Nonempty := by
        rcases eq_empty_or_nonempty (A : Set H) with hA_empty | hA_nonempty
        · exfalso
          apply hA_ne_bot
          rw [← AffineSubspace.coe_eq_bot_iff]
          exact hA_empty
        · exact hA_nonempty
      have hC_convex : Convex ℝ C := by simpa [hCA] using A.convex
      have hA_closed : IsClosed (A : Set H) := by
        simpa [← hCA] using hC_closed
      have hdir_closed : IsClosed (A.direction : Set H) := by
        exact (AffineSubspace.isClosed_direction_iff A).mpr hA_closed
      have hproj : A.direction.HasOrthogonalProjection :=
        @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ A.direction
          hdir_closed.completeSpace_coe
      have hdir_ne_top : A.direction ≠ ⊤ := by
        intro hdir_top
        exact hA_ne_top <|
          (AffineSubspace.direction_eq_top_iff_of_nonempty hA_nonempty).mp hdir_top
      have horth_ne_bot : A.directionᗮ ≠ ⊥ := by
        intro horth_bot
        exact hdir_ne_top
          ((@Submodule.orthogonal_eq_bot_iff _ _ _ _ _ A.direction hproj).mp horth_bot)
      obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp horth_ne_bot
      have hC_int_empty : interior C = ∅ := by
        refine not_nonempty_iff_eq_empty.mp ?_
        rintro ⟨x, hx_int⟩
        apply hA_ne_top
        have hconvHull_int : (interior (convexHull ℝ C)).Nonempty := by
          simpa [hC_convex.convexHull_eq] using ⟨x, hx_int⟩
        have hspan_top : affineSpan ℝ C = ⊤ :=
          affineSpan_eq_top_of_nonempty_interior hconvHull_int
        simpa [hCA, AffineSubspace.affineSpan_coe] using hspan_top
      have hspts : spts C = C := by
        ext x
        constructor
        · intro hx
          exact supportPoints_subset hx
        · intro hxC
          have hxA : x ∈ (A : Set H) := by simpa [hCA] using hxC
          rw [supportPoints_eq_setOf_nontrivial_normalCone]
          have hne :
              (((A.directionᗮ : Submodule ℝ H) : Set H) \ ({0} : Set H)) ≠ ∅ := by
            exact nonempty_iff_ne_empty.mp ⟨u, by simp [hu_mem, hu_ne]⟩
          simpa [hCA, AffineSubspace.normalCone_eq_orthogonal_direction A hxA] using hne
      have hfrontier : frontier C = C := by
        rw [frontier, hC_closed.closure_eq, hC_int_empty, sdiff_empty]
      rw [hspts, hfrontier]

omit [CompleteSpace H] in
/-- In finite dimension, a closed convex set has support points exactly at its frontier. -/
theorem supportPoints_eq_frontier_of_closed_convex_finiteDimensional {C : Set H}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) [FiniteDimensional ℝ H] :
    spts C = frontier C := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hxC : x ∈ C := supportPoints_subset hx
    rw [supportPoints_eq_setOf_nontrivial_normalCone] at hx
    change normalCone C x \ ({0} : Set H) ≠ ∅ at hx
    refine ⟨subset_closure hxC, ?_⟩
    intro hx_int
    have hNx := (mem_interior_iff_normalCone_eq_singleton_zero_of_convex
      hC_convex ⟨x, hx_int⟩ hxC).mp hx_int
    exact hx (by rw [hNx, sdiff_self])
  · intro x hx
    have hxC : x ∈ C := by
      simpa only [hC_closed.closure_eq] using hx.1
    have hNx_ne :
        normalCone C x ≠ ({0} : Set H) := by
      intro hNx
      exact hx.2 <|
        (mem_interior_of_normalCone_eq_singleton_zero_of_finiteDimensional
          hC_convex hxC hNx)
    rw [supportPoints_eq_setOf_nontrivial_normalCone]
    exact normalCone_diff_singleton_nonempty_of_mem hxC hNx_ne

/-- The support points of a closed convex set in a real Hilbert space are exactly its
frontier if the set has nonempty interior, is an affine subspace, or the ambient space
is finite-dimensional. -/
theorem supportPoints_eq_frontier_of_interior_or_affine_or_finiteDim
    {C : Set H} (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (h :
      (interior C).Nonempty ∨
        (∃ A : AffineSubspace ℝ H, C = (A : Set H)) ∨
        FiniteDimensional ℝ H) :
    spts C = frontier C := by
  rcases h with hC_int_nonempty | h_affine | hfd
  · exact supportPoints_eq_frontier_of_closed_convex_nonempty_interior
      hC_closed hC_convex hC_int_nonempty
  · rcases h_affine with ⟨A, hCA⟩
    exact supportPoints_eq_frontier_of_closed_affineSubspace hC_closed hCA
  · exact @supportPoints_eq_frontier_of_closed_convex_finiteDimensional H _ _ C
      hC_closed hC_convex hfd

end Set
