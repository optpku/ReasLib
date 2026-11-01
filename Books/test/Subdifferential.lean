import ReasLib.Analysis.Calculus.Subdifferential
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Convex
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
import ReasLib.Analysis.Convex.Subdifferential.All
import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import ReasLib.MergeRecovery.PrivateAccess

open Set InnerProductSpace

-- Generic normed-space results do not require an inner product or completeness.
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {x : E} {p q : StrongDual ℝ E}
example (h : HasFDerivAt f p x) : frechetSubdifferentialAt f x = {p} :=
  h.frechetSubdifferentialAt_eq_singleton
example (h : HasFDerivAt g p x) :
    q ∈ frechetSubdifferentialAt (f+g) x ↔ q-p ∈ frechetSubdifferentialAt f x :=
  h.mem_frechetSubdifferentialAt_add_iff
example (hp : p ∈ frechetSubdifferentialAt f x)
    (hq : q ∈ frechetSubdifferentialAt (-f) x) : p = -q :=
  eq_neg_of_mem_frechetSubdifferentialAt_neg hp hq
example (hf : ConvexOn ℝ univ f) :
    frechetSubdifferentialAt f x = subdifferentialAt f x :=
  hf.frechetSubdifferentialAt_eq_subdifferentialAt
example : subdifferentialWithinAt f ∅ x = univ := by
  ext p; simp [subdifferentialWithinAt]
end Normed

-- These representations remain meaningful in incomplete inner product spaces.
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x v : E}
example : v ∈ innerProductFrechetSubdifferentialAt f x ↔
    toDualMap ℝ E v ∈ frechetSubdifferentialAt f x := Iff.rfl
example (h : v ∈ innerProductFrechetSubdifferentialAt f x) :
    v ∈ innerProductLimitingSubdifferentialAt f x :=
  innerProductFrechetSubdifferentialAt_subset_limiting f x h
end InnerProduct

example (f : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    subdifferentialWithinAt f ∅ x = univ := by
  ext p; simp [subdifferentialWithinAt]
