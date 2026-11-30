module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction

@[expose] public section

universe u v

variable {E : Type u} {F : Type v} [SMul NNReal E] [SMul ℝ F]

/-- A function `f` is positively homogeneous of real degree `p` on `s` when `s` is closed under
nonnegative scalar multiplication and scaling an input in `s` by `τ : NNReal` scales its value
by `Real.rpow (τ : ℝ) p`. -/
structure IsPositivelyHomogeneousOn (p : ℝ) (s : Set E) (f : E → F) : Prop where
  /-- A positively homogeneous function has a domain closed under nonnegative scalar
  multiplication. -/
  smul_mem {x : E} (hx : x ∈ s) (τ : NNReal) : τ • x ∈ s
  /-- A positively homogeneous function satisfies the prescribed nonnegative scaling identity on
  its domain. -/
  map_smul {x : E} (hx : x ∈ s) (τ : NNReal) :
    f (τ • x) = Real.rpow (τ : ℝ) p • f x

namespace IsPositivelyHomogeneousOn

variable {p : ℝ} {s : Set E} {f : E → F}

/-- The domain `s` of a positively homogeneous function as a subaction of the nonnegative real
scalars. -/
def toSubMulAction (h : IsPositivelyHomogeneousOn p s f) : SubMulAction NNReal E where
  carrier := s
  smul_mem' := fun τ _ hx ↦ h.smul_mem hx τ

/-- Membership in the subaction of a positively homogeneous function's domain is membership in the
original set `s`. -/
@[simp] theorem mem_toSubMulAction (h : IsPositivelyHomogeneousOn p s f) {x : E} :
    x ∈ h.toSubMulAction ↔ x ∈ s :=
  Iff.rfl

end IsPositivelyHomogeneousOn
