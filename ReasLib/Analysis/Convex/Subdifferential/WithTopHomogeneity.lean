module

public import ReasLib.Analysis.Convex.Homogeneity
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

public section

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a real-valued function `f` that is positively homogeneous of degree one on a real
inner-product space, the subdifferential of its pointwise `WithTop ℝ` lift at `x` is the
intersection of the subdifferential at the origin with the touching set
`{g | inner ℝ g x = f x}`. -/
-- The support inequalities at zero and twice x give the touching equality by homogeneity.
-- This equality identifies the affine supports at x and at zero, with no convexity hypothesis.
theorem subdifferential_eq_subdifferential_zero_of_posHomogeneous
    {f : E → ℝ} (hf_hom : IsPositivelyHomogeneousOn 1 Set.univ f) (x : E) :
    ∂ (fun y ↦ (f y : WithTop ℝ))(x) =
      ∂ (fun y ↦ (f y : WithTop ℝ))(0) ∩ {g | inner ℝ g x = f x} := by
  have h0 : f 0 = 0 := by
    simpa [NNReal.smul_def, Real.rpow_one] using
      hf_hom.map_smul (Set.mem_univ x) (0 : NNReal)
  ext g
  constructor
  · intro hg
    have hsub : ∀ y : E, f y ≥ f x + inner ℝ g (y - x) :=
      mem_subdifferential_coe_real_iff.mp hg
    have hfx_le : f x ≤ inner ℝ g x := by
      have hzero : 0 ≥ f x - inner ℝ g x := by
        simpa [h0, sub_eq_add_neg] using hsub 0
      linarith
    have htwo : f ((2 : ℝ) • x) = 2 * f x := by
      simpa [NNReal.smul_def, Real.rpow_one, smul_eq_mul] using
        hf_hom.map_smul (Set.mem_univ x) (2 : NNReal)
    have hinner_le : inner ℝ g x ≤ f x := by
      have hdiff : (2 : ℝ) • x - x = x := by simp [two_smul]
      have htwo_sub : f ((2 : ℝ) • x) ≥ f x + inner ℝ g x := by
        simpa only [hdiff] using hsub ((2 : ℝ) • x)
      linarith
    have htouch : inner ℝ g x = f x := le_antisymm hinner_le hfx_le
    refine ⟨?_, htouch⟩
    exact mem_subdifferential_coe_real_iff.mpr <| fun y ↦ by
      calc
        f y ≥ f x + inner ℝ g (y - x) := hsub y
        _ = inner ℝ g y := by
          rw [sub_eq_add_neg, inner_add_right, inner_neg_right]
          linarith
        _ = f 0 + inner ℝ g (y - 0) := by
          simp [h0]
  · rintro ⟨hg0, htouch⟩
    change inner ℝ g x = f x at htouch
    have hsub0 : ∀ y : E, f y ≥ f 0 + inner ℝ g (y - 0) :=
      mem_subdifferential_coe_real_iff.mp hg0
    exact mem_subdifferential_coe_real_iff.mpr <| fun y ↦ by
      calc
        f y ≥ f 0 + inner ℝ g (y - 0) := hsub0 y
        _ = inner ℝ g y := by simp [h0]
        _ = f x + inner ℝ g (y - x) := by
          rw [← htouch, sub_eq_add_neg, inner_add_right, inner_neg_right]
          linarith
