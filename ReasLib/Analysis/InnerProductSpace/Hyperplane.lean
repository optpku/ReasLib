module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Affine hyperplanes in real inner product spaces

The affine hyperplane determined by a normal vector and an offset, expressed as the
level set of the associated inner-product functional.
-/

universe u

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane with normal vector `a` and offset `b`, the set of points `x` in a
real inner product space whose inner product with `a` equals `b`. -/
public noncomputable def hyperplane (a : E) (b : ℝ) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set ℝ)).comap (((innerSL ℝ a).toLinearMap).toAffineMap)

/-- A point lies in the affine hyperplane `hyperplane a b` exactly when its inner product
with the normal vector `a` equals the offset `b`. -/
@[simp] public theorem mem_hyperplane_iff (a : E) (b : ℝ) (x : E) :
    x ∈ hyperplane a b ↔ ⟪a, x⟫ = b := by
  rw [hyperplane, AffineSubspace.mem_comap]
  simp

section

open WithLp

variable {ι : Type*} [Fintype ι]

/-- The pullback of an affine hyperplane to the coordinate space `ι → ℝ` along the
canonical `L²` equivalence `toLp 2`. -/
public noncomputable def coordinateHyperplane (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι))

/-- A coordinate vector `x` lies in `coordinateHyperplane a b` exactly when
`dotProduct a x = b`. -/
@[simp] public theorem mem_coordinateHyperplane_iff (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHyperplane a b ↔ dotProduct a x = b := by
  change toLp 2 x ∈ hyperplane (toLp 2 a) b ↔ dotProduct a x = b
  rw [mem_hyperplane_iff]
  rw [show inner ℝ (toLp 2 a) (toLp 2 x) = dotProduct a x by
    simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp a x)]

/-- Pulling the coordinate hyperplane back along `ofLp` recovers the intrinsic Euclidean
hyperplane with normal `toLp 2 a` and offset `b`. -/
public lemma preimage_coordinateHyperplane_eq_hyperplane (a : (ι → ℝ)) (b : ℝ) :
    ((fun y : (EuclideanSpace ℝ ι) ↦ y.ofLp) ⁻¹' coordinateHyperplane a b) =
      (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι)) := by
  -- Unfold the coordinate view and cancel the `ofLp`/`toLp` transport on the Euclidean owner.
  ext y
  simp [coordinateHyperplane]

end

@[expose] public section

/-- The normal-direction correction `x + ((z - ⟪a, x⟫) / α) • a` with arbitrary scalar
parameter `α`. For `α = ‖a‖²` and nonzero `a`, it has inner product `z` with `a`. -/
noncomputable def rank_one_section (a x : E) (α z : ℝ) : E :=
  x + (((z - ⟪a, x⟫) / α) • a)

/-- For a nonzero normal vector, the normalized rank-one correction has the prescribed
inner product with that vector. -/
lemma inner_rank_one_section_eq (a x : E) (ha : a ≠ 0) (z : ℝ) :
    ⟪a, rank_one_section a x (‖a‖ ^ 2) z⟫ = z := by
  have hα : ‖a‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  -- Expand the section and collapse the rank-one correction with `⟪a, a⟫ = ‖a‖²`.
  calc
    ⟪a, rank_one_section a x (‖a‖ ^ 2) z⟫
        = ⟪a, x⟫ + ((z - ⟪a, x⟫) / (‖a‖ ^ 2)) * ⟪a, a⟫ := by
            simp [rank_one_section, inner_add_right, real_inner_smul_right]
    _ = ⟪a, x⟫ + ((z - ⟪a, x⟫) / (‖a‖ ^ 2)) * (‖a‖ ^ 2) := by
            rw [real_inner_self_eq_norm_sq]
    _ = z := by
            field_simp [hα]
            ring

/-- For a nonzero normal vector, the squared displacement splits into the squared
normalized rank-one correction and the squared orthogonal residual. -/
lemma rank_one_section_norm_sq_split (a x u : E) (ha : a ≠ 0) :
    ‖u - x‖ ^ (2 : ℕ) =
      ‖rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x‖ ^ (2 : ℕ) +
        ‖u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫‖ ^ (2 : ℕ) := by
  let c : E := (((⟪a, u⟫ - ⟪a, x⟫) / (‖a‖ ^ 2)) • a)
  let r : E := u - rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫
  have horth : inner ℝ c r = 0 := by
    have hr : inner ℝ a r = 0 := by
      -- The residual stays in the kernel of the rank-one functional.
      calc
        inner ℝ a r = ⟪a, u⟫ - ⟪a, rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫⟫ := by
            simp [r, inner_sub_right]
        _ = 0 := by
            simp [inner_rank_one_section_eq a x ha ⟪a, u⟫]
    -- Orthogonality follows because `c` is a scalar multiple of `a`.
    calc
      inner ℝ c r = ((⟪a, u⟫ - ⟪a, x⟫) / (‖a‖ ^ 2)) * inner ℝ a r := by
          rw [show c = (((⟪a, u⟫ - ⟪a, x⟫) / (‖a‖ ^ 2)) • a) by rfl, real_inner_smul_left]
      _ = 0 := by simp [hr]
  have hdecomp : u - x = c + r := by
    -- This is the explicit affine-fiber decomposition around the section point.
    simp [c, r, rank_one_section, sub_eq_add_neg, add_left_comm, add_comm]
  have hsplit :
      ‖u - x‖ ^ (2 : ℕ) = ‖c‖ ^ (2 : ℕ) + ‖r‖ ^ (2 : ℕ) := by
    -- Apply the real Pythagorean identity to the orthogonal decomposition.
    calc
      ‖u - x‖ ^ (2 : ℕ) = ‖c + r‖ ^ (2 : ℕ) := by rw [hdecomp]
      _ = ‖c‖ ^ (2 : ℕ) + 2 * inner ℝ c r + ‖r‖ ^ (2 : ℕ) := norm_add_sq_real _ _
      _ = ‖c‖ ^ (2 : ℕ) + ‖r‖ ^ (2 : ℕ) := by simp [horth]
  have hc_eq : rank_one_section a x (‖a‖ ^ 2) ⟪a, u⟫ - x = c := by
    simp [rank_one_section, c]
  simpa [r, hc_eq] using hsplit

end
