module

public import ReasLib.Analysis.Convex.FiniteCombination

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
