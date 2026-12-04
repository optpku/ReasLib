module

public import ReasLib.Analysis.Convex.SampledAffineMinorant.Basic
public import ReasLib.Analysis.Convex.Subdifferential.WithTop

@[expose] public section

noncomputable section

universe uE uι

open scoped BigOperators WithTopConvexAnalysis

variable {ι : Type uι}
variable {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluating a weighted sum of sampled affine minorants at `x` gives the weighted sum of
their pointwise values `f (y i) + ⟪g i, x - y i⟫`. -/
@[simp] theorem sum_smul_sampledAffineMinorant_apply [Fintype ι]
    (α : ι → ℝ) (y g : ι → E) (f : E → ℝ) (x : E) :
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x =
      ∑ i, α i * (f (y i) + inner ℝ (g i) (x - y i)) := by
  classical
  let s : Finset ι := Finset.univ
  change (s.sum fun i ↦ α i • sampledAffineMinorant (y i) (g i) (f (y i))) x =
    s.sum fun i ↦ α i * (f (y i) + inner ℝ (g i) (x - y i))
  clear_value s
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s his ih =>
      simp [his, ih, sampledAffineMinorant_apply]

/-- A weighted sum of sampled subgradient affine minorants lies below the real-valued
function `f` when all weights are nonnegative and their sum is one. -/
theorem sum_smul_sampledAffineMinorant_le
    [Fintype ι] {f : E → ℝ} (y g : ι → E)
    (hsubgrad : ∀ i, g i ∈ ∂ (fun z ↦ (f z : WithTop ℝ))((y i)))
    (α : ι → ℝ) (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) (x : E) :
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x ≤ f x := by
  have hsupport : ∀ i, f (y i) + inner ℝ (g i) (x - y i) ≤ f x := by
    intro i
    exact (mem_subdifferential_coe_real_iff.mp (hsubgrad i)) x
  calc
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x
        = ∑ i, α i * (f (y i) + inner ℝ (g i) (x - y i)) := by
          rw [sum_smul_sampledAffineMinorant_apply]
    _ ≤ ∑ i, α i * f x := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hsupport i) (hα_nonneg i)
    _ = (∑ i, α i) * f x := by
      rw [Finset.sum_mul]
    _ = f x := by
      rw [hα_sum, one_mul]

