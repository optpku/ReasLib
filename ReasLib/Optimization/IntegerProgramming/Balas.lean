module

public import Mathlib.Analysis.Convex.Hull
public import ReasLib.Optimization.LinearProgramming
import Mathlib.Analysis.Convex.Combination

open scoped BigOperators Matrix Pointwise

public section

/-- The lifted polyhedron in Balas' formulation consists of triples `(x, xParts, δ)` where
the block vectors sum to `x`, the nonnegative weights sum to one, and each block satisfies
`A i *ᵥ xParts i ≤ δ i • b i`. -/
@[expose] def balas_lifted_polyhedron
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ) :
    Set ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) :=
  {y |
    (∀ i : Fin k, A i *ᵥ y.2.1 i ≤ y.2.2 i • b i) ∧
      (∑ i : Fin k, y.2.1 i = y.1) ∧
      (∑ i : Fin k, y.2.2 i = 1) ∧
      (∀ i : Fin k, 0 ≤ y.2.2 i)}

/-- Membership in the Balas lifted polyhedron is exactly the system
`Aᵢ xⁱ ≤ δᵢ bⁱ`, `∑ xⁱ = x`, `∑ δᵢ = 1`, and `δᵢ ≥ 0`. -/
theorem mem_balas_lifted_polyhedron_iff
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (x : Fin n → ℝ)
    (xParts : Fin k → Fin n → ℝ)
    (δ : Fin k → ℝ) :
    (x, xParts, δ) ∈ balas_lifted_polyhedron m A b ↔
      (∀ i : Fin k, A i *ᵥ xParts i ≤ δ i • b i) ∧
        (∑ i : Fin k, xParts i = x) ∧
        (∑ i : Fin k, δ i = 1) ∧
        (∀ i : Fin k, 0 ≤ δ i) := by
  rfl

/-- In a Balas lifted point, scaling the block `xParts i` by the inverse of its strictly
positive weight `δ i` recovers a point of the input polyhedron `A i *ᵥ y ≤ b i`. -/
theorem balas_inv_smul_mem_primal_feasible_region
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {i : Fin k}
    (hLifted : (x, xParts, δ) ∈ balas_lifted_polyhedron m A b)
    (hδ : 0 < δ i) :
    (δ i)⁻¹ • xParts i ∈ primal_feasible_region (A i) (b i) := by
  rcases (mem_balas_lifted_polyhedron_iff m A b x xParts δ).1 hLifted with
    ⟨hineq, -, -, -⟩
  change A i *ᵥ ((δ i)⁻¹ • xParts i) ≤ b i
  intro j
  have hij : (A i *ᵥ xParts i) j ≤ δ i * b i j := by
    simpa [Pi.smul_apply, smul_eq_mul] using hineq i j
  have hdiv : (A i *ᵥ xParts i) j / δ i ≤ b i j := by
    refine (div_le_iff₀ hδ).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hij
  simpa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using hdiv

/-- The projection of the Balas lifted polyhedron onto the `x`-coordinates. -/
@[expose] def balas_x_projection
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ) : Set (Fin n → ℝ) :=
  Prod.fst '' balas_lifted_polyhedron m A b

/-- Membership in the `x`-projection of the Balas lifted polyhedron is existence of compatible
auxiliary variables `(xParts, δ)`. -/
theorem mem_balas_x_projection_iff
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (x : Fin n → ℝ) :
    x ∈ balas_x_projection m A b ↔
      ∃ xParts : Fin k → Fin n → ℝ, ∃ δ : Fin k → ℝ,
        (x, xParts, δ) ∈ balas_lifted_polyhedron m A b := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2.1, y.2.2, hy⟩
  · rintro ⟨xParts, δ, hLifted⟩
    exact ⟨(x, xParts, δ), hLifted, rfl⟩

/-- Activating only the `i`-th block shows that each input polyhedron `Aᵢ x ≤ bⁱ` lies inside
the Balas `x`-projection. -/
theorem primal_feasible_region_subset_balas_x_projection
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (i : Fin k) :
    primal_feasible_region (A i) (b i) ⊆ balas_x_projection m A b := by
  intro x hx
  rw [mem_balas_x_projection_iff]
  refine ⟨Pi.single i x, Pi.single i (1 : ℝ), ?_⟩
  rw [mem_balas_lifted_polyhedron_iff m A b x (Pi.single i x) (Pi.single i (1 : ℝ))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji
      simpa using (mem_primal_feasible_region_iff (A j) (b j) x).mp hx
    · simp [hji]
  · ext t
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hji
      simp [hji]
  · simp
  · intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]

/-- A point of one input polyhedron belongs to the Balas `x`-projection by activating only its
own block. -/
theorem mem_balas_x_projection_of_mem_primal_feasible_region
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    {i : Fin k}
    {x : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region (A i) (b i)) :
    x ∈ balas_x_projection m A b :=
  primal_feasible_region_subset_balas_x_projection m A b i hx

/-- The Balas `x`-projection is convex because convex combinations of lifted witnesses remain
lifted witnesses. -/
theorem convex_balas_x_projection
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ) :
    Convex ℝ (balas_x_projection m A b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_balas_x_projection_iff] at hx hy ⊢
  rcases hx with ⟨xParts, δ, hLiftedX⟩
  rcases hy with ⟨yParts, ε, hLiftedY⟩
  rcases (mem_balas_lifted_polyhedron_iff m A b x xParts δ).1 hLiftedX with
    ⟨hineqX, hsumX, hsumδ, hδnonneg⟩
  rcases (mem_balas_lifted_polyhedron_iff m A b y yParts ε).1 hLiftedY with
    ⟨hineqY, hsumY, hsumε, hεnonneg⟩
  let zParts : Fin k → Fin n → ℝ := fun i ↦ a • xParts i + c • yParts i
  let ζ : Fin k → ℝ := fun i ↦ a * δ i + c * ε i
  refine ⟨zParts, ζ, ?_⟩
  rw [mem_balas_lifted_polyhedron_iff m A b (a • x + c • y) zParts ζ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have hxij : (A i *ᵥ xParts i) j ≤ δ i * b i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using hineqX i j
    have hyij : (A i *ᵥ yParts i) j ≤ ε i * b i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using hineqY i j
    have hax : a * (A i *ᵥ xParts i) j ≤ a * (δ i * b i j) := by
      exact mul_le_mul_of_nonneg_left hxij ha
    have hcy : c * (A i *ᵥ yParts i) j ≤ c * (ε i * b i j) := by
      exact mul_le_mul_of_nonneg_left hyij hc
    have hsum := add_le_add hax hcy
    simpa [zParts, ζ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      left_distrib, right_distrib, mul_add, add_mul, mul_assoc] using hsum
  · calc
      ∑ i : Fin k, zParts i = ∑ i : Fin k, (a • xParts i + c • yParts i) := by
        rfl
      _ = a • ∑ i : Fin k, xParts i + c • ∑ i : Fin k, yParts i := by
        rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
      _ = a • x + c • y := by
        rw [hsumX, hsumY]
  · calc
      ∑ i : Fin k, ζ i = ∑ i : Fin k, (a * δ i + c * ε i) := by
        rfl
      _ = a * ∑ i : Fin k, δ i + c * ∑ i : Fin k, ε i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by
        simpa [hsumδ, hsumε] using hac
  · intro i
    exact add_nonneg (mul_nonneg ha (hδnonneg i)) (mul_nonneg hc (hεnonneg i))

section

variable {n k : ℕ}
variable (m : Fin k → ℕ)
variable (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
variable (b : ∀ i : Fin k, Fin (m i) → ℝ)

/-- The convex hull of the union of the primal feasible regions `A i *ᵥ y ≤ b i`
is contained in their Balas coordinate projection. -/
theorem convexHull_iUnion_primal_feasible_region_subset_balas_x_projection :
    convexHull ℝ (⋃ i : Fin k, primal_feasible_region (A i) (b i)) ⊆
      balas_x_projection m A b := by
  refine convexHull_min ?_ (convex_balas_x_projection m A b)
  intro y hy
  rcases Set.mem_iUnion.1 hy with ⟨i, hyi⟩
  exact primal_feasible_region_subset_balas_x_projection m A b i hyi

/-- A point in the convex hull of the union of the primal feasible regions belongs
to their Balas coordinate projection. -/
theorem mem_balas_x_projection_of_mem_convexHull_iUnion
    (y : Fin n → ℝ)
    (hy : y ∈ convexHull ℝ (⋃ i : Fin k, primal_feasible_region (A i) (b i))) :
    y ∈ balas_x_projection m A b :=
  (convexHull_iUnion_primal_feasible_region_subset_balas_x_projection m A b) hy

/-- A point `y` in the convex hull of the union of the primal feasible regions admits
Balas block vectors `yParts i` summing to `y` and nonnegative weights `x i` summing to one,
with `A i *ᵥ yParts i ≤ x i • b i` in each block. -/
theorem exists_balas_parts_of_mem_convexHull_iUnion
    (y : Fin n → ℝ)
    (hy : y ∈ convexHull ℝ (⋃ i : Fin k, primal_feasible_region (A i) (b i))) :
    ∃ yParts : Fin k → Fin n → ℝ, ∃ x : Fin k → ℝ,
      (∀ i : Fin k, A i *ᵥ yParts i ≤ x i • b i) ∧
        (∑ i : Fin k, yParts i = y) ∧
        (∑ i : Fin k, x i = 1) ∧
        (∀ i : Fin k, 0 ≤ x i) := by
  have hyProj : y ∈ balas_x_projection m A b :=
    mem_balas_x_projection_of_mem_convexHull_iUnion m A b y hy
  rcases (mem_balas_x_projection_iff m A b y).1 hyProj with ⟨yParts, x, hLifted⟩
  exact ⟨yParts, x, (mem_balas_lifted_polyhedron_iff m A b y yParts x).1 hLifted⟩

end

namespace Disjunctive

/-- The bounded lifted disjunctive relaxation with selector block in `[0, 1]^k`. -/
@[expose] def boundedLiftedRelaxation
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ) :
    Set ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) :=
  {p |
    p ∈ balas_lifted_polyhedron m A b ∧
      (∀ i : Fin k, 0 ≤ p.2.1 i ∧ p.2.1 i ≤ p.2.2 i • u i) ∧
      (∀ i : Fin k, p.2.2 i ≤ 1)}

/-- Membership in `boundedLiftedRelaxation m A b u` is the Balas lifted polyhedron together with
the bounding inequalities `0 ≤ yⁱ ≤ xᵢ uⁱ` and `xᵢ ≤ 1`. -/
theorem mem_boundedLiftedRelaxation_iff_mem_balas_lifted_polyhedron
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    (y : Fin n → ℝ)
    (yParts : Fin k → Fin n → ℝ)
    (x : Fin k → ℝ) :
    (y, yParts, x) ∈ boundedLiftedRelaxation m A b u ↔
      (y, yParts, x) ∈ balas_lifted_polyhedron m A b ∧
        (∀ i : Fin k, 0 ≤ yParts i ∧ yParts i ≤ x i • u i) ∧
        (∀ i : Fin k, x i ≤ 1) :=
  Iff.rfl

/-- Membership in `boundedLiftedRelaxation m A b u` is exactly the bounded lifted system with the
selector block relaxed to `[0, 1]^k` and total selector mass `1`. -/
theorem mem_boundedLiftedRelaxation_iff
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    (y : Fin n → ℝ)
    (yParts : Fin k → Fin n → ℝ)
    (x : Fin k → ℝ) :
    (y, yParts, x) ∈ boundedLiftedRelaxation m A b u ↔
      (∑ i : Fin k, yParts i = y) ∧
        (∀ i : Fin k, A i *ᵥ yParts i ≤ x i • b i) ∧
        (∀ i : Fin k, 0 ≤ yParts i ∧ yParts i ≤ x i • u i) ∧
        (∀ i : Fin k, 0 ≤ x i ∧ x i ≤ 1) ∧
        (∑ i : Fin k, x i = (1 : ℝ)) := by
  constructor
  · rintro ⟨hLifted, hBounds, hUpper⟩
    rcases (mem_balas_lifted_polyhedron_iff m A b y yParts x).1 hLifted with
      ⟨hineq, hsum, hSelectorSum, hNonneg⟩
    exact ⟨hsum, hineq, hBounds, fun i ↦ ⟨hNonneg i, hUpper i⟩, hSelectorSum⟩
  · rintro ⟨hsum, hineq, hBounds, hSelectorBox, hSelectorSum⟩
    exact ⟨(mem_balas_lifted_polyhedron_iff m A b y yParts x).2
        ⟨hineq, hsum, hSelectorSum, fun i ↦ (hSelectorBox i).1⟩,
      hBounds, fun i ↦ (hSelectorBox i).2⟩

/-- The bounded one-hot lifted disjunctive set with selector block in `{0, 1}^k`. -/
@[expose] def boundedLiftedSet
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ) :
    Set ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) :=
  {p |
    p ∈ boundedLiftedRelaxation m A b u ∧
      ∀ i : Fin k, p.2.2 i = 0 ∨ p.2.2 i = 1}

/-- Membership in `boundedLiftedSet m A b u` is the relaxed bounded lift together with binary
selector coordinates. -/
theorem mem_boundedLiftedSet_iff_mem_boundedLiftedRelaxation
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    (y : Fin n → ℝ)
    (yParts : Fin k → Fin n → ℝ)
    (x : Fin k → ℝ) :
    (y, yParts, x) ∈ boundedLiftedSet m A b u ↔
      (y, yParts, x) ∈ boundedLiftedRelaxation m A b u ∧
        (∀ i : Fin k, x i = 0 ∨ x i = 1) :=
  Iff.rfl

/-- The bounded one-hot lifted set sits inside its relaxed bounded lift. -/
theorem boundedLiftedSet_subset_boundedLiftedRelaxation
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ) :
    boundedLiftedSet m A b u ⊆ boundedLiftedRelaxation m A b u := by
  intro p hp
  exact (mem_boundedLiftedSet_iff_mem_boundedLiftedRelaxation m A b u p.1 p.2.1 p.2.2).1 hp |>.1

/-- Membership in `boundedLiftedSet m A b u` is exactly the bounded lifted system with binary
selector coordinates and one active selector in total. -/
theorem mem_boundedLiftedSet_iff
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    (y : Fin n → ℝ)
    (yParts : Fin k → Fin n → ℝ)
    (x : Fin k → ℝ) :
    (y, yParts, x) ∈ boundedLiftedSet m A b u ↔
      (∑ i : Fin k, yParts i = y) ∧
        (∀ i : Fin k, A i *ᵥ yParts i ≤ x i • b i) ∧
        (∀ i : Fin k, 0 ≤ yParts i ∧ yParts i ≤ x i • u i) ∧
        (∀ i : Fin k, x i = 0 ∨ x i = 1) ∧
        (∑ i : Fin k, x i = (1 : ℝ)) := by
  constructor
  · rintro ⟨hRelaxed, hBinary⟩
    rcases (mem_boundedLiftedRelaxation_iff m A b u y yParts x).1 hRelaxed with
      ⟨hsum, hineq, hBounds, hSelectorBox, hSelectorSum⟩
    exact ⟨hsum, hineq, hBounds, hBinary, hSelectorSum⟩
  · rintro ⟨hsum, hineq, hBounds, hBinary, hSelectorSum⟩
    have hSelectorBox : ∀ i : Fin k, 0 ≤ x i ∧ x i ≤ 1 := by
      intro i
      rcases hBinary i with hxi | hxi
      · constructor <;> simp [hxi]
      · constructor <;> simp [hxi]
    exact ⟨(mem_boundedLiftedRelaxation_iff m A b u y yParts x).2
        ⟨hsum, hineq, hBounds, hSelectorBox, hSelectorSum⟩,
      hBinary⟩

section

variable {n k : ℕ}
variable (m : Fin k → ℕ)
variable (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
variable (b : ∀ i : Fin k, Fin (m i) → ℝ)
variable (u : Fin k → Fin n → ℝ)

/-- A binary vector of total mass one has one active coordinate,
and every other coordinate vanishes. -/
private lemma exists_activeSelector_of_binary_sum_eq_one
    (x : Fin k → ℝ)
    (hBinary : ∀ i : Fin k, x i = 0 ∨ x i = 1)
    (hSum : ∑ i : Fin k, x i = (1 : ℝ)) :
    ∃ i : Fin k, x i = 1 ∧ ∀ j : Fin k, j ≠ i → x j = 0 := by
  classical
  have hNonneg : ∀ i : Fin k, 0 ≤ x i := by
    intro i
    rcases hBinary i with hi | hi
    · simp [hi]
    · simp [hi]
  have hActive : ∃ i : Fin k, x i = 1 := by
    by_contra hNoActive
    push Not at hNoActive
    have hZero : ∀ i : Fin k, x i = 0 := by
      intro i
      rcases hBinary i with hi | hi
      · exact hi
      · exact (hNoActive i hi).elim
    have hZeroSum : ∑ i : Fin k, x i = 0 := by
      simp [hZero]
    exact zero_ne_one (hZeroSum.symm.trans hSum)
  obtain ⟨i, hi⟩ := hActive
  refine ⟨i, hi, ?_⟩
  intro j hji
  have hEraseSum : (Finset.univ.erase i).sum x = 0 := by
    have hDecompose :
        (Finset.univ.erase i).sum x + x i = ∑ j : Fin k, x j :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    rw [hi] at hDecompose
    have hCancel : (Finset.univ.erase i).sum x + 1 = 0 + 1 := by
      calc
        (Finset.univ.erase i).sum x + 1 = ∑ j : Fin k, x j := hDecompose
        _ = 1 := hSum
        _ = 0 + 1 := (zero_add 1).symm
    exact add_right_cancel hCancel
  exact
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ hNonneg l)).1 hEraseSum j (by simp [hji])

/-- A vector in a selector-scaled box vanishes when its selector
vanishes. -/
private lemma block_eq_zero_of_mem_scaledBox_of_selector_eq_zero
    (v u : Fin n → ℝ) (x : ℝ)
    (hv : v ∈ Set.Icc (0 : Fin n → ℝ) (x • u))
    (hx : x = 0) :
    v = 0 := by
  subst x
  -- The scaled upper endpoint is zero, so the two box inequalities squeeze the block to zero.
  exact le_antisymm (by simpa using hv.2) hv.1

/-- Membership in one bounded branch supplies the corresponding
one-hot lifted witness. -/
private lemma oneHotBinaryWitness_of_mem_boundedBranch
    (y : Fin n → ℝ) (i : Fin k)
    (hy : y ∈ primal_feasible_region (A i) (b i) ∩ Set.Icc (0 : Fin n → ℝ) (u i)) :
    ∃ x : Fin k → ℝ, ∃ yParts : Fin k → Fin n → ℝ,
      (∑ j : Fin k, yParts j, ∑ j : Fin k, x j) = (y, (1 : ℝ)) ∧
        (∀ j : Fin k,
          yParts j ∈ primal_feasible_region (A j) (x j • b j) ∩
            Set.Icc (0 : Fin n → ℝ) (x j • u j)) ∧
        (∀ j : Fin k, x j ∈ ({0, 1} : Set ℝ)) := by
  classical
  refine ⟨Pi.single i 1, Pi.single i y, ?_, ?_, ?_⟩
  · -- Both finite sums retain only the active coordinate.
    apply Prod.ext
    · simp
    · simp
  · -- The active block is the given branch point; every inactive block is identically zero.
    intro j
    by_cases hji : j = i
    · subst j
      simpa using hy
    · simp [mem_primal_feasible_region_iff, hji]
  · -- A one-hot selector takes only the values zero and one.
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]

/-- A point belongs to the union of the bounded branch polyhedra
`primal_feasible_region (A i) (b i) ∩ Set.Icc 0 (u i)` exactly when it admits binary selector
variables and block vectors satisfying the explicit bounded lifted system. -/
theorem mem_iUnion_boundedPolyhedra_iff_exists_binary_witness
    (y : Fin n → ℝ) :
    y ∈ ⋃ i : Fin k, primal_feasible_region (A i) (b i) ∩ Set.Icc (0 : Fin n → ℝ) (u i) ↔
      ∃ x : Fin k → ℝ, ∃ yParts : Fin k → Fin n → ℝ,
        (∑ i : Fin k, yParts i, ∑ i : Fin k, x i) = (y, (1 : ℝ)) ∧
          (∀ i : Fin k,
            yParts i ∈ primal_feasible_region (A i) (x i • b i) ∩
              Set.Icc (0 : Fin n → ℝ) (x i • u i)) ∧
          (∀ i : Fin k, x i ∈ ({0, 1} : Set ℝ)) := by
  constructor
  · intro hy
    -- Choose the branch containing `y` and use its canonical one-hot witness.
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    exact oneHotBinaryWitness_of_mem_boundedBranch m A b u y i hi
  · rintro ⟨x, yParts, hSum, hBlocks, hBinarySet⟩
    -- Split the paired normalization equation and convert set membership to binary equations.
    have hySum : ∑ i : Fin k, yParts i = y := congrArg Prod.fst hSum
    have hxSum : ∑ i : Fin k, x i = (1 : ℝ) := congrArg Prod.snd hSum
    have hBinary : ∀ i : Fin k, x i = 0 ∨ x i = 1 := by
      intro i
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hBinarySet i
    obtain ⟨i, hi, hInactive⟩ :=
      exists_activeSelector_of_binary_sum_eq_one x hBinary hxSum
    have hInactiveBlocks : ∀ j : Fin k, j ≠ i → yParts j = 0 := by
      intro j hji
      exact block_eq_zero_of_mem_scaledBox_of_selector_eq_zero
        (yParts j) (u j) (x j) (hBlocks j).2 (hInactive j hji)
    have hPartsSum : (∑ j : Fin k, yParts j) = yParts i := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        exact hInactiveBlocks j hji
      · simp
    have hiPart : yParts i = y := hPartsSum.symm.trans hySum
    have hiBlock :
        y ∈ primal_feasible_region (A i) (b i) ∩ Set.Icc (0 : Fin n → ℝ) (u i) := by
      simpa [hi, hiPart] using hBlocks i
    -- The unique active block recovers `y`, hence witnesses membership in the union.
    exact Set.mem_iUnion.mpr ⟨i, hiBlock⟩

/-- A point belongs to the union of the branch polyhedra intersected with their boxes
if and only if it is the first coordinate of a triple in `boundedLiftedSet`. -/
theorem mem_iUnion_boundedPolyhedra_iff_mem_boundedLiftedSet
    (y : Fin n → ℝ) :
    y ∈ ⋃ i : Fin k, primal_feasible_region (A i) (b i) ∩ Set.Icc (0 : Fin n → ℝ) (u i) ↔
      ∃ yParts : Fin k → Fin n → ℝ, ∃ x : Fin k → ℝ,
        (y, yParts, x) ∈ Disjunctive.boundedLiftedSet m A b u := by
  constructor
  · intro hy
    -- Repackage the explicit binary witness through the lifted-set membership theorem.
    rcases (mem_iUnion_boundedPolyhedra_iff_exists_binary_witness m A b u y).1 hy with
      ⟨x, yParts, hSum, hBlocks, hBinarySet⟩
    have hySum : ∑ i : Fin k, yParts i = y := congrArg Prod.fst hSum
    have hxSum : ∑ i : Fin k, x i = (1 : ℝ) := congrArg Prod.snd hSum
    have hBinary : ∀ i : Fin k, x i = 0 ∨ x i = 1 := by
      intro i
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hBinarySet i
    refine ⟨yParts, x, (Disjunctive.mem_boundedLiftedSet_iff m A b u y yParts x).2 ?_⟩
    exact ⟨hySum, fun i ↦ (mem_primal_feasible_region_iff _ _ _).1 (hBlocks i).1,
      fun i ↦ (hBlocks i).2, hBinary, hxSum⟩
  · rintro ⟨yParts, x, hLifted⟩
    -- Expand canonical lifted-set membership and restore the paired explicit witness equation.
    rcases (Disjunctive.mem_boundedLiftedSet_iff m A b u y yParts x).1 hLifted with
      ⟨hySum, hPolyhedra, hBoxes, hBinary, hxSum⟩
    refine (mem_iUnion_boundedPolyhedra_iff_exists_binary_witness m A b u y).2 ?_
    refine ⟨x, yParts, Prod.ext hySum hxSum, ?_, ?_⟩
    · intro i
      exact ⟨(mem_primal_feasible_region_iff _ _ _).2 (hPolyhedra i), hBoxes i⟩
    · intro i
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hBinary i

end

/-- The one-hot point at selector `i` has active block `yParts i` scaled by `(x i)⁻¹`. -/
private noncomputable def oneHotBoundedLiftedPoint
    {n k : ℕ}
    (yParts : Fin k → Fin n → ℝ)
    (x : Fin k → ℝ)
    (i : Fin k) :
    ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) :=
  ((x i)⁻¹ • yParts i, Pi.single i ((x i)⁻¹ • yParts i), Pi.single i (1 : ℝ))

/-- The bounded lifted relaxation is convex. -/
lemma convex_boundedLiftedRelaxation
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ) :
    Convex ℝ (boundedLiftedRelaxation m A b u) := by
  intro p hp q hq a c ha hc hac
  rcases p with ⟨x, xParts, δ⟩
  rcases q with ⟨y, yParts, ε⟩
  rw [mem_boundedLiftedRelaxation_iff m A b u] at hp hq ⊢
  rcases hp with ⟨hsumX, hineqX, hBoundsX, hδBox, hδsum⟩
  rcases hq with ⟨hsumY, hineqY, hBoundsY, hεBox, hεsum⟩
  let zParts : Fin k → Fin n → ℝ := fun i ↦ a • xParts i + c • yParts i
  let ζ : Fin k → ℝ := fun i ↦ a * δ i + c * ε i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- The block decomposition equation is preserved by convex combination.
    calc
      ∑ i : Fin k, zParts i = ∑ i : Fin k, (a • xParts i + c • yParts i) := by
        rfl
      _ = a • ∑ i : Fin k, xParts i + c • ∑ i : Fin k, yParts i := by
        rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
      _ = a • x + c • y := by
        rw [hsumX, hsumY]
  · -- Each matrix inequality is preserved rowwise by the same convex combination.
    intro i j
    have hxij : (A i *ᵥ xParts i) j ≤ δ i * b i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using hineqX i j
    have hyij : (A i *ᵥ yParts i) j ≤ ε i * b i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using hineqY i j
    have hax : a * (A i *ᵥ xParts i) j ≤ a * (δ i * b i j) := by
      exact mul_le_mul_of_nonneg_left hxij ha
    have hcy : c * (A i *ᵥ yParts i) j ≤ c * (ε i * b i j) := by
      exact mul_le_mul_of_nonneg_left hyij hc
    have hsum := add_le_add hax hcy
    simpa [zParts, ζ, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      left_distrib, right_distrib, mul_add, add_mul, mul_assoc] using hsum
  · -- The box bounds are also preserved componentwise.
    intro i
    constructor
    · intro j
      exact add_nonneg (mul_nonneg ha ((hBoundsX i).1 j)) (mul_nonneg hc ((hBoundsY i).1 j))
    · intro j
      have hxij : xParts i j ≤ δ i * u i j := by
        simpa [Pi.smul_apply, smul_eq_mul] using (hBoundsX i).2 j
      have hyij : yParts i j ≤ ε i * u i j := by
        simpa [Pi.smul_apply, smul_eq_mul] using (hBoundsY i).2 j
      have hax : a * xParts i j ≤ a * (δ i * u i j) := by
        exact mul_le_mul_of_nonneg_left hxij ha
      have hcy : c * yParts i j ≤ c * (ε i * u i j) := by
        exact mul_le_mul_of_nonneg_left hyij hc
      have hsum := add_le_add hax hcy
      simpa [zParts, ζ, Pi.smul_apply, smul_eq_mul, left_distrib, right_distrib, mul_add,
        add_mul, mul_assoc] using hsum
  · -- The selector interval constraints remain in `[0, 1]`.
    intro i
    constructor
    · exact add_nonneg (mul_nonneg ha (hδBox i).1) (mul_nonneg hc (hεBox i).1)
    · have hax : a * δ i ≤ a * 1 := by
        exact mul_le_mul_of_nonneg_left (hδBox i).2 ha
      have hcy : c * ε i ≤ c * 1 := by
        exact mul_le_mul_of_nonneg_left (hεBox i).2 hc
      have hsum := add_le_add hax hcy
      have hsum' : a * δ i + c * ε i ≤ a + c := by
        simpa [mul_one] using hsum
      calc
        a * δ i + c * ε i ≤ a + c := hsum'
        _ = 1 := hac
  · -- The selectors still sum to one.
    calc
      ∑ i : Fin k, ζ i = ∑ i : Fin k, (a * δ i + c * ε i) := by
        rfl
      _ = a * ∑ i : Fin k, δ i + c * ∑ i : Fin k, ε i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 1 := by
        simpa [hδsum, hεsum] using hac

/-- A block of a relaxed point vanishes when its selector coordinate is zero. -/
private lemma part_eq_zero_of_selector_eq_zero
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    {y : Fin n → ℝ}
    {yParts : Fin k → Fin n → ℝ}
    {x : Fin k → ℝ}
    (hRelaxed : (y, yParts, x) ∈ boundedLiftedRelaxation m A b u)
    {i : Fin k}
    (hxi : x i = 0) :
    yParts i = 0 := by
  rcases (mem_boundedLiftedRelaxation_iff m A b u y yParts x).1 hRelaxed with
    ⟨-, -, hBounds, -, -⟩
  -- The lower and upper bounds squeeze every coordinate of the block to zero.
  ext j
  have hLower : 0 ≤ yParts i j := (hBounds i).1 j
  have hUpper : yParts i j ≤ 0 := by
    simpa [hxi, Pi.smul_apply, smul_eq_mul] using (hBounds i).2 j
  exact le_antisymm hUpper hLower

/-- Scaling a relaxed block with positive selector `x i` by `(x i)⁻¹` puts it in the box
`0 ≤ · ≤ u i`. -/
private lemma scaled_part_mem_box_of_positive_selector
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    {y : Fin n → ℝ}
    {yParts : Fin k → Fin n → ℝ}
    {x : Fin k → ℝ}
    (hRelaxed : (y, yParts, x) ∈ boundedLiftedRelaxation m A b u)
    {i : Fin k}
    (hxi : 0 < x i) :
    0 ≤ (x i)⁻¹ • yParts i ∧ (x i)⁻¹ • yParts i ≤ u i := by
  rcases (mem_boundedLiftedRelaxation_iff m A b u y yParts x).1 hRelaxed with
    ⟨-, -, hBounds, _, _⟩
  constructor
  · -- Positivity survives scaling by a positive inverse.
    intro j
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hxi)) ((hBounds i).1 j)
  · -- Divide the upper bound by the positive selector.
    intro j
    have hij : yParts i j ≤ x i * u i j := by
      simpa [Pi.smul_apply, smul_eq_mul] using (hBounds i).2 j
    have hdiv : yParts i j / x i ≤ u i j := by
      refine (div_le_iff₀ hxi).2 ?_
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hij
    simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hdiv

/-- For a positive selector of a relaxed point, the normalized one-hot point belongs to the
bounded one-hot lifted set. -/
private lemma oneHotPoint_mem_boundedLiftedSet_of_pos
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ)
    {y : Fin n → ℝ}
    {yParts : Fin k → Fin n → ℝ}
    {x : Fin k → ℝ}
    (hRelaxed : (y, yParts, x) ∈ boundedLiftedRelaxation m A b u)
    {i : Fin k}
    (hxi : 0 < x i) :
    oneHotBoundedLiftedPoint yParts x i ∈ boundedLiftedSet m A b u := by
  rcases (mem_boundedLiftedRelaxation_iff_mem_balas_lifted_polyhedron m A b u y yParts x).1
      hRelaxed with ⟨hLifted, -, -⟩
  rw [mem_boundedLiftedSet_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Only the active block contributes to the reconstructed first component.
    ext j
    rw [Fintype.sum_eq_single i]
    · simp [oneHotBoundedLiftedPoint]
    · intro l hli
      simp [oneHotBoundedLiftedPoint, hli]
  · -- The active block satisfies the scaled input inequalities, and all others are zero.
    intro l
    by_cases hli : l = i
    · subst hli
      simpa [oneHotBoundedLiftedPoint] using
        (mem_primal_feasible_region_iff _ _ _).1
          (balas_inv_smul_mem_primal_feasible_region m A b hLifted hxi)
    · simp [oneHotBoundedLiftedPoint, hli]
  · -- The active block satisfies the scaled box bounds, and inactive blocks are zero.
    intro l
    by_cases hli : l = i
    · subst hli
      simpa [oneHotBoundedLiftedPoint] using
        scaled_part_mem_box_of_positive_selector m A b u hRelaxed hxi
    · constructor <;> simp [oneHotBoundedLiftedPoint, hli]
  · -- The selector vector is one-hot, hence binary.
    intro l
    by_cases hli : l = i <;> simp [oneHotBoundedLiftedPoint, hli]
  · -- The one-hot selector vector sums to one.
    rw [Fintype.sum_eq_single i]
    · simp [oneHotBoundedLiftedPoint]
    · intro l hli
      simp [oneHotBoundedLiftedPoint, hli]

/-- Every relaxed bounded point is a convex combination of the
one-hot points attached to its positive selectors. -/
lemma boundedLiftedRelaxation_subset_convexHull_boundedLiftedSet
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ) :
    boundedLiftedRelaxation m A b u ⊆ convexHull ℝ (boundedLiftedSet m A b u) := by
  intro p hp
  rcases p with ⟨y, yParts, x⟩
  rcases (mem_boundedLiftedRelaxation_iff m A b u y yParts x).1 hp with
    ⟨hsum, -, -, hxBox, hxsum⟩
  classical
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < x i
  let z : Fin k → ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) :=
    fun i ↦ oneHotBoundedLiftedPoint yParts x i
  have hzMem : ∀ i ∈ s, z i ∈ boundedLiftedSet m A b u := by
    intro i hi
    have hxi : 0 < x i := by
      simpa [s] using (Finset.mem_filter.1 hi).2
    simpa [z] using oneHotPoint_mem_boundedLiftedSet_of_pos m A b u hp hxi
  have hweights_nonneg : ∀ i ∈ s, 0 ≤ x i := by
    intro i hi
    exact (hxBox i).1
  have hweights_sum : Finset.sum s x = (1 : ℝ) := by
    have hzero_not_pos :
        Finset.sum (Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < x i)) x = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hnotpos : ¬ 0 < x i := by
        simpa using (Finset.mem_filter.1 hi).2
      exact le_antisymm (le_of_not_gt hnotpos) (hxBox i).1
    have hpartition :
        Finset.sum s x + Finset.sum (Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < x i)) x =
          ∑ i : Fin k, x i := by
      simpa [s] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin k ↦ 0 < x i) x)
    calc
      Finset.sum s x =
          Finset.sum s x + Finset.sum (Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < x i)) x := by
        rw [hzero_not_pos, add_zero]
      _ = ∑ i : Fin k, x i := hpartition
      _ = 1 := hxsum
  have hrecover :
      ∀ i : Fin k, x i • ((x i)⁻¹ • yParts i) = yParts i := by
    intro i
    by_cases hxi : 0 < x i
    · -- On active selectors, multiplying by the selector undoes the normalization.
      simp [smul_smul, hxi.ne', one_smul]
    · -- On inactive selectors, both the selector and the block vanish.
      have hxi0 : x i = 0 := le_antisymm (le_of_not_gt hxi) (hxBox i).1
      have hyi0 : yParts i = 0 := part_eq_zero_of_selector_eq_zero m A b u hp hxi0
      simp [hxi0, hyi0]
  have hweighted_eq_total :
      Finset.sum s (fun i ↦ x i • z i) = ∑ i : Fin k, x i • z i := by
    have hzero_not_pos :
        Finset.sum (Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < x i)) (fun i ↦ x i • z i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hnotpos : ¬ 0 < x i := by
        simpa using (Finset.mem_filter.1 hi).2
      have hxi0 : x i = 0 := le_antisymm (le_of_not_gt hnotpos) (hxBox i).1
      simp [z, hxi0]
    have hpartition :
        Finset.sum s (fun i ↦ x i • z i) +
            Finset.sum (Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < x i)) (fun i ↦ x i • z i) =
          ∑ i : Fin k, x i • z i := by
      simpa [s] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin k ↦ 0 < x i) (fun i ↦ x i • z i))
    calc
      Finset.sum s (fun i ↦ x i • z i) =
          Finset.sum s (fun i ↦ x i • z i) +
            Finset.sum (Finset.univ.filter (fun i : Fin k ↦ ¬ 0 < x i)) (fun i ↦ x i • z i) := by
        rw [hzero_not_pos, add_zero]
      _ = ∑ i : Fin k, x i • z i := hpartition
  have hfirst_term : ∀ i : Fin k, x i • (z i).1 = yParts i := by
    intro i
    simpa [z, oneHotBoundedLiftedPoint] using hrecover i
  have hpart_term :
      ∀ i : Fin k, x i • (z i).2.1 = fun j : Fin k ↦ if i = j then yParts i else 0 := by
    intro i
    ext j l
    by_cases hji : i = j
    · subst j
      have hrecj : (x i • ((x i)⁻¹ • yParts i)) l = yParts i l := by
        exact congrArg (fun f : Fin n → ℝ ↦ f l) (hrecover i)
      simpa [z, oneHotBoundedLiftedPoint, Pi.smul_apply, smul_eq_mul] using hrecj
    · simp [z, oneHotBoundedLiftedPoint, hji, Pi.smul_apply, smul_eq_mul]
  have hselector_term :
      ∀ i : Fin k, x i • (z i).2.2 = x i • fun j : Fin k ↦ if i = j then 1 else 0 := by
    intro i
    ext j
    by_cases hji : i = j <;> simp [z, oneHotBoundedLiftedPoint, hji, Pi.smul_apply, smul_eq_mul]
  have hrepr_total : ∑ i : Fin k, x i • z i = (y, yParts, x) := by
    refine Prod.ext ?_ ?_
    · -- The first component recovers `y = ∑ i yⁱ`.
      ext j
      let evalFirst : ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) →+ ℝ :=
        { toFun := fun p ↦ p.1 j
          map_zero' := rfl
          map_add' := by
            intro p q
            rfl }
      have hmap :
          ((∑ i : Fin k, x i • z i).1) j = ∑ i : Fin k, (x i • (z i).1) j := by
        change evalFirst (∑ i : Fin k, x i • z i) = ∑ i : Fin k, evalFirst (x i • z i)
        rw [map_sum]
      calc
        ((∑ i : Fin k, x i • z i).1) j = ∑ i : Fin k, (x i • (z i).1) j := hmap
        _ = ∑ i : Fin k, yParts i j := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact congrArg (fun f : Fin n → ℝ ↦ f j) (hfirst_term i)
        _ = y j := by
          simpa using congrArg (fun f : Fin n → ℝ ↦ f j) hsum
    · refine Prod.ext ?_ ?_
      · -- The part family recovers by summing the weighted one-hot blocks.
        ext j l
        let evalPart : ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) →+ ℝ :=
          { toFun := fun p ↦ p.2.1 j l
            map_zero' := rfl
            map_add' := by
              intro p q
              rfl }
        have hmap :
            ((∑ i : Fin k, x i • z i).2.1 j) l =
              ∑ i : Fin k, ((x i • (z i).2.1) j) l := by
          change evalPart (∑ i : Fin k, x i • z i) = ∑ i : Fin k, evalPart (x i • z i)
          rw [map_sum]
        calc
          ((∑ i : Fin k, x i • z i).2.1 j) l = ∑ i : Fin k, ((x i • (z i).2.1) j) l := hmap
          _ = ∑ i : Fin k, ((fun j' : Fin k ↦ if i = j' then yParts i else 0) j) l := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact congrArg (fun f : Fin k → Fin n → ℝ ↦ f j l) (hpart_term i)
          _ = yParts j l := by
            rw [Fintype.sum_eq_single j]
            · simp
            · intro i hij
              simp [hij]
      · -- The selector family recovers by summing the weighted coordinate vectors.
        ext j
        let evalSelector : ((Fin n → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)) →+ ℝ :=
          { toFun := fun p ↦ p.2.2 j
            map_zero' := rfl
            map_add' := by
              intro p q
              rfl }
        have hmap :
            ((∑ i : Fin k, x i • z i).2.2) j = ∑ i : Fin k, ((x i • (z i).2.2) j) := by
          change evalSelector (∑ i : Fin k, x i • z i) = ∑ i : Fin k, evalSelector (x i • z i)
          rw [map_sum]
        calc
          ((∑ i : Fin k, x i • z i).2.2) j = ∑ i : Fin k, ((x i • (z i).2.2) j) := hmap
          _ = ∑ i : Fin k, (x i • (fun j : Fin k ↦ if i = j then 1 else 0) j) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact congrArg (fun f : Fin k → ℝ ↦ f j) (hselector_term i)
          _ = x j := by
            rw [Fintype.sum_eq_single j]
            · simp
            · intro i hij
              simp [hij]
  have hsum_mem :
      Finset.sum s (fun i ↦ x i • z i) ∈ convexHull ℝ (boundedLiftedSet m A b u) := by
    -- The positive-selector support points lie in the set, so their weighted sum stays in the hull.
    exact (convex_convexHull ℝ (boundedLiftedSet m A b u)).sum_mem hweights_nonneg hweights_sum
      (fun i hi ↦ (subset_convexHull ℝ (boundedLiftedSet m A b u)) (hzMem i hi))
  -- The weighted sum equals the original point, so the point lies in the convex hull.
  have hrepr : Finset.sum s (fun i ↦ x i • z i) = (y, yParts, x) := by
    rw [hweighted_eq_total, hrepr_total]
  exact hrepr ▸ hsum_mem

/-- The convex hull of the bounded one-hot lifted disjunctive set equals the
same lifted system with the selector block relaxed from `{0, 1}^k` to `[0, 1]^k`. -/
theorem convexHull_boundedLiftedSet_eq_relaxation
    {n k : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℝ)
    (b : ∀ i : Fin k, Fin (m i) → ℝ)
    (u : Fin k → Fin n → ℝ) :
    convexHull ℝ (boundedLiftedSet m A b u) = boundedLiftedRelaxation m A b u := by
  apply le_antisymm
  · -- Every one-hot bounded point is already relaxed, and the relaxation is convex.
    exact convexHull_min
      (boundedLiftedSet_subset_boundedLiftedRelaxation m A b u)
      (convex_boundedLiftedRelaxation m A b u)
  · -- Every relaxed point is the convex combination of its positive-selector one-hot witnesses.
    exact boundedLiftedRelaxation_subset_convexHull_boundedLiftedSet m A b u

end Disjunctive
