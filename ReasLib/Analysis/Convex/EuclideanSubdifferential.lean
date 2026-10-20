module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

universe u

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector subdifferential in a real inner product space is the inverse image of the
continuous-dual subdifferential along the Riesz map. -/
abbrev euclideanSubdifferential (f : E → EReal) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' strongDualSubdifferential f x

/-- A vector belongs to the vector subdifferential exactly when its Riesz functional belongs
to the continuous-dual subdifferential. -/
@[simp] theorem mem_euclideanSubdifferential_iff
    {f : E → EReal} {x z : E} :
    z ∈ euclideanSubdifferential f x ↔
      toDualMap ℝ E z ∈ strongDualSubdifferential f x :=
  Iff.rfl

/-- The vector subdifferential of a real-valued function is the vector subdifferential of
its pointwise coercion to the extended reals. -/
abbrev euclideanSubdifferentialAt (f : E → ℝ) (x : E) : Set E :=
  euclideanSubdifferential (fun y ↦ (f y : EReal)) x

/-- A vector belongs to the subdifferential of a real-valued function exactly when its
Riesz functional belongs to the continuous-dual subdifferential of that function. -/
@[simp] theorem mem_euclideanSubdifferentialAt_iff
    {f : E → ℝ} {x z : E} :
    z ∈ euclideanSubdifferentialAt f x ↔
      toDualMap ℝ E z ∈ subdifferentialAt f x :=
  mem_euclideanSubdifferential_iff

end
