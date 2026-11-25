module

public import ReasLib.Analysis.Convex.ExtremeRay
public import ReasLib.Analysis.Convex.ProjectionCone
import ReasLib.Set.FunctionLaws
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

open scoped Matrix

/-- The projection cone with two rows and no eliminated columns. -/
private def zeroProjectionConeFin2 : Set (Fin 2 → ℝ) :=
  Matrix.projectionCone (0 : Matrix (Fin 2) (Fin 0) ℝ)

/-- The unit vector along the first coordinate axis of `ℝ²`. -/
private def firstCoordinateRay : Fin 2 → ℝ := Pi.single 0 1

/-- The unit vector along the second coordinate axis of `ℝ²`. -/
private def secondCoordinateRay : Fin 2 → ℝ := Pi.single 1 1

/-- The coefficient matrix of two identical scalar inequalities. -/
private def chosenA : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 1

/-- The coefficient matrix of the system with no eliminated variables. -/
private def chosenB : Matrix (Fin 2) (Fin 0) ℝ := 0

/-- The common upper bound of one for both scalar inequalities. -/
private def chosenb : Fin 2 → ℝ := fun _ ↦ 1

/-- If a weighted sum of two nonnegative reals is zero and both weights are positive,
both reals vanish. -/
private lemma positiveWeightedSumEqZeroOfNonneg
    {μ₁ μ₂ a b : ℝ}
    (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂)
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hsum : μ₁ * a + μ₂ * b = 0) :
    a = 0 ∧ b = 0 := by
  -- Each weighted term is nonnegative, so their sum can vanish only termwise.
  have hμ₁a_nonneg : 0 ≤ μ₁ * a := mul_nonneg (le_of_lt hμ₁) ha
  have hμ₂b_nonneg : 0 ≤ μ₂ * b := mul_nonneg (le_of_lt hμ₂) hb
  obtain ⟨hμ₁a_zero, hμ₂b_zero⟩ :=
    (add_eq_zero_iff_of_nonneg hμ₁a_nonneg hμ₂b_nonneg).mp hsum
  constructor
  · exact (mul_eq_zero.mp hμ₁a_zero).resolve_left hμ₁.ne'
  · exact (mul_eq_zero.mp hμ₂b_zero).resolve_left hμ₂.ne'

/-- With `B = 0` on `Fin 2 × Fin 0`, the projection cone is exactly the
coordinatewise nonnegative orthant. -/
private lemma memZeroProjectionConeFin2_iff
    {u : Fin 2 → ℝ} :
    u ∈ zeroProjectionConeFin2 ↔ 0 ≤ u := by
  -- The left-kernel condition is automatic because there are no `z`-columns.
  change u ∈ Matrix.projectionCone chosenB ↔ 0 ≤ u
  rw [Matrix.mem_projectionCone_iff]
  exact ⟨And.left, fun hu ↦ ⟨hu, funext fun j ↦ Fin.elim0 j⟩⟩

/-- Each coordinate ray of the `Fin 2` orthant lies in the chosen
projection cone. -/
private lemma coordinateRay_mem_zeroProjectionCone
    (t : Fin 2) :
    (Pi.single t (1 : ℝ) : Fin 2 → ℝ) ∈ zeroProjectionConeFin2 := by
  -- Coordinate rays are pointwise nonnegative, so they satisfy the orthant description.
  refine memZeroProjectionConeFin2_iff.mpr ?_
  intro i
  fin_cases t <;> fin_cases i <;> simp [Pi.single]

/-- Any nonzero orthant vector whose second coordinate is `0` lies on the
first coordinate ray. -/
private lemma sameRayFirstCoordinateRayOfZeroProjectionCone
    {r : Fin 2 → ℝ}
    (hr : r ∈ zeroProjectionConeFin2)
    (hr1 : r 1 = 0)
    (hr_ne_zero : r ≠ 0) :
    SameRay ℝ r firstCoordinateRay := by
  have hr_nonneg : 0 ≤ r := memZeroProjectionConeFin2_iff.mp hr
  -- Nonnegativity plus `r 1 = 0` leaves only the first coordinate as a possible support.
  have hr0_ne : r 0 ≠ 0 := by
    intro hr0
    apply hr_ne_zero
    ext i
    fin_cases i <;> simp [hr0, hr1]
  have hr0_pos : 0 < r 0 := lt_of_le_of_ne (hr_nonneg 0) (Ne.symm hr0_ne)
  have hr_eq : r = r 0 • firstCoordinateRay := by
    ext i
    fin_cases i <;> simp [firstCoordinateRay, Pi.single, hr1]
  -- Rewriting `r` as a positive multiple of the first coordinate ray identifies the ray.
  rw [hr_eq]
  exact SameRay.sameRay_pos_smul_left firstCoordinateRay hr0_pos

/-- Any nonzero orthant vector whose first coordinate is `0` lies on the
second coordinate ray. -/
private lemma sameRaySecondCoordinateRayOfZeroProjectionCone
    {r : Fin 2 → ℝ}
    (hr : r ∈ zeroProjectionConeFin2)
    (hr0 : r 0 = 0)
    (hr_ne_zero : r ≠ 0) :
    SameRay ℝ r secondCoordinateRay := by
  have hr_nonneg : 0 ≤ r := memZeroProjectionConeFin2_iff.mp hr
  -- Symmetrically, vanishing of the first coordinate forces support on the second ray.
  have hr1_ne : r 1 ≠ 0 := by
    intro hr1
    apply hr_ne_zero
    ext i
    fin_cases i <;> simp [hr0, hr1]
  have hr1_pos : 0 < r 1 := lt_of_le_of_ne (hr_nonneg 1) (Ne.symm hr1_ne)
  have hr_eq : r = r 1 • secondCoordinateRay := by
    ext i
    fin_cases i <;> simp [secondCoordinateRay, Pi.single, hr0]
  -- Rewriting `r` as a positive multiple of the second coordinate ray identifies the ray.
  rw [hr_eq]
  exact SameRay.sameRay_pos_smul_left secondCoordinateRay hr1_pos

/-- The two coordinate rays in `ℝ²` are not the same ray. -/
private lemma firstCoordinateRayNotSameRaySecondCoordinateRay :
    ¬ SameRay ℝ firstCoordinateRay secondCoordinateRay := by
  intro hsame
  have hfirst_ne_zero : firstCoordinateRay ≠ 0 := by
    simp [firstCoordinateRay, Pi.single]
  have hsecond_ne_zero : secondCoordinateRay ≠ 0 := by
    simp [secondCoordinateRay, Pi.single]
  -- Positive proportionality would force a positive scalar to vanish in the first coordinate.
  rcases hsame.exists_pos hfirst_ne_zero hsecond_ne_zero with ⟨a, b, ha, hb, hab⟩
  have hab0 := congrArg (fun r : Fin 2 → ℝ ↦ r 0) hab
  simp [firstCoordinateRay, secondCoordinateRay, Pi.single] at hab0
  exact ha.ne' hab0

/-- Each coordinate ray is an extreme ray of the orthant
`zeroProjectionConeFin2`. -/
private lemma coordinateRayIsExtremeOfZeroProjectionCone
    (t : Fin 2) :
    IsExtremeRayOfCone zeroProjectionConeFin2 (Pi.single t (1 : ℝ)) := by
  fin_cases t
  · have hmem : firstCoordinateRay ∈ zeroProjectionConeFin2 :=
      coordinateRay_mem_zeroProjectionCone 0
    have hne : firstCoordinateRay ≠ 0 := by
      simp [firstCoordinateRay, Pi.single]
    refine (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨Matrix.projectionPointedCone chosenB, rfl⟩ hmem hne).2 ?_
    intro hproper
    rcases hproper with
      ⟨u, v, hu, hv, hu_ne, hv_ne, huv_not_same, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
    have hu_nonneg : 0 ≤ u := memZeroProjectionConeFin2_iff.mp hu
    have hv_nonneg : 0 ≤ v := memZeroProjectionConeFin2_iff.mp hv
    -- The second coordinate of `e₀ = μ₁ u + μ₂ v` forces both second coordinates to vanish.
    have hcoord := congrArg (fun r : Fin 2 → ℝ ↦ r 1) hdecomp
    have hsum : μ₁ * u 1 + μ₂ * v 1 = 0 := by
      simpa [firstCoordinateRay, secondCoordinateRay, Pi.add_apply, Pi.smul_apply,
        Pi.single] using hcoord.symm
    have huv_second_zero :=
      positiveWeightedSumEqZeroOfNonneg hμ₁ hμ₂ (hu_nonneg 1) (hv_nonneg 1) hsum
    have hu_same : SameRay ℝ u firstCoordinateRay :=
      sameRayFirstCoordinateRayOfZeroProjectionCone hu huv_second_zero.1 hu_ne
    have hv_same : SameRay ℝ v firstCoordinateRay :=
      sameRayFirstCoordinateRayOfZeroProjectionCone hv huv_second_zero.2 hv_ne
    have huv_same : SameRay ℝ u v :=
      SameRay.trans hu_same hv_same.symm (fun hzero ↦ False.elim (hne hzero))
    exact huv_not_same huv_same
  · have hmem : secondCoordinateRay ∈ zeroProjectionConeFin2 :=
      coordinateRay_mem_zeroProjectionCone 1
    have hne : secondCoordinateRay ≠ 0 := by
      simp [secondCoordinateRay, Pi.single]
    refine (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨Matrix.projectionPointedCone chosenB, rfl⟩ hmem hne).2 ?_
    intro hproper
    rcases hproper with
      ⟨u, v, hu, hv, hu_ne, hv_ne, huv_not_same, μ₁, μ₂, hμ₁, hμ₂, hdecomp⟩
    have hu_nonneg : 0 ≤ u := memZeroProjectionConeFin2_iff.mp hu
    have hv_nonneg : 0 ≤ v := memZeroProjectionConeFin2_iff.mp hv
    -- The first coordinate of `e₁ = μ₁ u + μ₂ v` forces both first coordinates to vanish.
    have hcoord := congrArg (fun r : Fin 2 → ℝ ↦ r 0) hdecomp
    have hsum : μ₁ * u 0 + μ₂ * v 0 = 0 := by
      simpa [firstCoordinateRay, secondCoordinateRay, Pi.add_apply, Pi.smul_apply,
        Pi.single] using hcoord.symm
    have huv_first_zero :=
      positiveWeightedSumEqZeroOfNonneg hμ₁ hμ₂ (hu_nonneg 0) (hv_nonneg 0) hsum
    have hu_same : SameRay ℝ u secondCoordinateRay :=
      sameRaySecondCoordinateRayOfZeroProjectionCone hu huv_first_zero.1 hu_ne
    have hv_same : SameRay ℝ v secondCoordinateRay :=
      sameRaySecondCoordinateRayOfZeroProjectionCone hv huv_first_zero.2 hv_ne
    have huv_same : SameRay ℝ u v :=
      SameRay.trans hu_same hv_same.symm (fun hzero ↦ False.elim (hne hzero))
    exact huv_not_same huv_same

/-- Every extreme ray of the orthant `zeroProjectionConeFin2` is generated
by one of the two coordinate rays. -/
private lemma sameRayCoordinateRayOfExtremeZeroProjectionCone
    {r : Fin 2 → ℝ}
    (hr : IsExtremeRayOfCone zeroProjectionConeFin2 r) :
    ∃ t : Fin 2, SameRay ℝ r (Pi.single t (1 : ℝ)) := by
  have hr_mem : r ∈ zeroProjectionConeFin2 := hr.mem
  have hr_nonneg : 0 ≤ r := memZeroProjectionConeFin2_iff.mp hr_mem
  have hr_ne_zero : r ≠ 0 := extremeRay_ne_zero hr
  -- If one coordinate vanishes, the vector lies on the corresponding coordinate ray.
  by_cases hr0 : r 0 = 0
  · exact ⟨1, sameRaySecondCoordinateRayOfZeroProjectionCone hr_mem hr0 hr_ne_zero⟩
  by_cases hr1 : r 1 = 0
  · exact ⟨0, sameRayFirstCoordinateRayOfZeroProjectionCone hr_mem hr1 hr_ne_zero⟩
  -- If both coordinates are positive, `r` splits as a proper conic combination of distinct rays.
  have hr0_pos : 0 < r 0 := lt_of_le_of_ne (hr_nonneg 0) (Ne.symm hr0)
  have hr1_pos : 0 < r 1 := lt_of_le_of_ne (hr_nonneg 1) (Ne.symm hr1)
  have hnotproper :
      ¬ ProperConicCombinationOfDistinctConeRays zeroProjectionConeFin2 r :=
    (isExtremeRayOfCone_iff_not_proper_conic_combination_of_distinct_rays
      ⟨Matrix.projectionPointedCone chosenB, rfl⟩ hr_mem hr_ne_zero).1 hr
  have hproper :
      ProperConicCombinationOfDistinctConeRays zeroProjectionConeFin2 r := by
    refine ⟨firstCoordinateRay, secondCoordinateRay, ?_, ?_, ?_, ?_,
      firstCoordinateRayNotSameRaySecondCoordinateRay, r 0, r 1, hr0_pos, hr1_pos, ?_⟩
    · exact coordinateRay_mem_zeroProjectionCone 0
    · exact coordinateRay_mem_zeroProjectionCone 1
    · simp [firstCoordinateRay, Pi.single]
    · simp [secondCoordinateRay, Pi.single]
    · -- The orthant vector decomposes as the sum of its two coordinate parts.
      ext i
      fin_cases i <;> simp [firstCoordinateRay, secondCoordinateRay, Pi.single]
  exact False.elim (hnotproper hproper)

/-- The `Fin 2` orthant projection cone is pointed. -/
private lemma zeroProjectionConePointedFin2 :
    is_pointed ℝ zeroProjectionConeFin2 := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  rw [mem_linealitySpace_iff] at hr
  have hzero_mem : (0 : Fin 2 → ℝ) ∈ zeroProjectionConeFin2 := by
    exact memZeroProjectionConeFin2_iff.mpr (by simp)
  -- Apply the lineality translation rule at the origin with scalars `1` and `-1`.
  have hr_mem : r ∈ zeroProjectionConeFin2 := by
    simpa using hr hzero_mem (1 : ℝ)
  have hneg_mem : -r ∈ zeroProjectionConeFin2 := by
    simpa using hr hzero_mem (-1 : ℝ)
  exact Matrix.eq_zero_of_mem_projectionCone_of_neg_mem hr_mem hneg_mem

/-- For the duplicated-row witness, every listed ray inequality is exactly
the scalar bound `x 0 ≤ 1`. -/
private lemma chosenWitnessRayInequality_iff
    (t : Fin 2)
    (x : Fin 1 → ℝ) :
    (Pi.single t (1 : ℝ)) ⬝ᵥ (chosenA *ᵥ x) ≤
      (Pi.single t (1 : ℝ)) ⬝ᵥ chosenb ↔
      x 0 ≤ 1 := by
  -- Each row of `A` and each entry of `b` is `1`, so both ray inequalities are identical.
  rw [single_one_dotProduct, single_one_dotProduct]
  simp only [Matrix.mulVec_apply_eq_sum, chosenA, chosenb, Fin.sum_univ_one, one_mul]

/-- There is a linear inequality system whose first-coordinate projection is described by
inequalities from a family of at least two extreme-ray multipliers, with exactly one
representative of each extreme ray of the projection cone up to `SameRay ℝ`. One indexed
inequality is already implied by all the others. -/
theorem exists_redundant_extreme_ray_projection_inequality :
    ∃ (m n p q : ℕ)
      (A : Matrix (Fin m) (Fin n) ℝ)
      (B : Matrix (Fin m) (Fin p) ℝ)
      (b : Fin m → ℝ)
      (rays : Fin q → Fin m → ℝ)
      (t₀ : Fin q),
      1 < q ∧
        Pairwise (fun i j ↦ ¬ SameRay ℝ (rays i) (rays j)) ∧
        (∀ t : Fin q, IsExtremeRayOfCone (Matrix.projectionCone B) (rays t)) ∧
        (∀ r : Fin m → ℝ, IsExtremeRayOfCone (Matrix.projectionCone B) r →
          ∃ t : Fin q, SameRay ℝ r (rays t)) ∧
        Prod.fst '' {xz : (Fin n → ℝ) × (Fin p → ℝ) | A *ᵥ xz.1 + B *ᵥ xz.2 ≤ b} =
          {x : Fin n → ℝ | ∀ t : Fin q, rays t ⬝ᵥ (A *ᵥ x) ≤ rays t ⬝ᵥ b} ∧
        {x : Fin n → ℝ | ∀ t : Fin q, rays t ⬝ᵥ (A *ᵥ x) ≤ rays t ⬝ᵥ b} =
          {x : Fin n → ℝ | ∀ t : Fin q,
              t ≠ t₀ → rays t ⬝ᵥ (A *ᵥ x) ≤ rays t ⬝ᵥ b} := by
  refine ⟨2, 1, 0, 2, chosenA, chosenB, chosenb, (fun t ↦ Pi.single t (1 : ℝ)), 0, ?_⟩
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · -- The two listed rays are genuinely distinct in `SameRay`.
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact firstCoordinateRayNotSameRaySecondCoordinateRay
    · exact fun h ↦ firstCoordinateRayNotSameRaySecondCoordinateRay h.symm
    · contradiction
  · -- Each listed multiplier is an extreme ray of the concrete projection cone.
    intro t
    exact coordinateRayIsExtremeOfZeroProjectionCone t
  · -- Every extreme ray of the concrete cone is represented by one of the listed rays.
    intro r hr
    exact sameRayCoordinateRayOfExtremeZeroProjectionCone hr
  · ext x
    rw [mem_image_fst_iff]
    constructor
    · rintro ⟨z, hxz⟩
      -- Any feasible witness gives the common row inequality `x 0 ≤ 1`.
      have hrow : x 0 ≤ 1 := by
        change chosenA *ᵥ x + (0 : Matrix (Fin 2) (Fin 0) ℝ) *ᵥ z ≤ chosenb at hxz
        simp only [Matrix.zero_mulVec, add_zero] at hxz
        simpa only [Matrix.mulVec_apply_eq_sum, chosenA, chosenb,
          Fin.sum_univ_one, one_mul] using hxz (0 : Fin 2)
      intro t
      exact (chosenWitnessRayInequality_iff t x).2 hrow
    · intro hx
      -- Conversely, the shared inequality already makes the unique `z`-choice feasible.
      have hrow : x 0 ≤ 1 :=
        (chosenWitnessRayInequality_iff 0 x).1 (hx 0)
      refine ⟨0, ?_⟩
      change chosenA *ᵥ x + chosenB *ᵥ (0 : Fin 0 → ℝ) ≤ chosenb
      simp only [Matrix.mulVec_zero, add_zero]
      intro i
      simpa only [Matrix.mulVec_apply_eq_sum, chosenA, chosenb,
        Fin.sum_univ_one, one_mul] using hrow
  · ext x
    constructor
    · intro hx t ht
      exact hx t
    · intro hx t
      fin_cases t
      · -- Dropping the first inequality loses nothing because the second one is identical.
        have hsecond :
            secondCoordinateRay ⬝ᵥ (chosenA *ᵥ x) ≤ secondCoordinateRay ⬝ᵥ chosenb :=
          hx 1 (by simp)
        exact (chosenWitnessRayInequality_iff 0 x).2
          ((chosenWitnessRayInequality_iff 1 x).1 hsecond)
      · exact hx 1 (by simp)
