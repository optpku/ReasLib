module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

noncomputable section

open scoped Gradient

universe u v

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

/-- The block partial gradient of a real-valued function on a finite L² product of complete real
inner product spaces is the corresponding coordinate of its ambient gradient. This definition
requires neither finite-dimensionality nor differentiability. -/
abbrev block_partial_gradient
    (i : ι) (f : PiLp (2 : ENNReal) E → ℝ) : PiLp (2 : ENNReal) E → E i :=
  fun x ↦ (∇ f x) i

/-- Canonical insertion of a vector into one block of a finite L² product. -/
abbrev block_single (i : ι) (d : E i) : PiLp (2 : ENNReal) E :=
  @PiLp.single (2 : ENNReal) _ _ (Classical.decEq _) _ i d

/-- Evaluating the block partial gradient gives the corresponding coordinate of the ambient
gradient on the finite L² product of complete real inner product spaces. -/
@[simp] theorem block_partial_gradient_eq_gradient
    (f : PiLp (2 : ENNReal) E → ℝ) (x : PiLp (2 : ENNReal) E) (i : ι) :
    block_partial_gradient i f x = (∇ f x) i :=
  rfl

/-- The ambient gradient on a finite L² product of complete real inner product spaces is the
family of its block partial gradients. -/
theorem gradient_eq_block_partial_gradient
    (f : PiLp (2 : ENNReal) E → ℝ) (x : PiLp (2 : ENNReal) E) :
    ∇ f x = fun i ↦ block_partial_gradient i f x :=
  rfl

/-- Composing the ambient dual functional with a coordinate insertion yields the dual functional induced by that coordinate. -/
lemma toDual_comp_block_single_eq_block_toDual
    [DecidableEq ι] (i : ι) (v : PiLp (2 : ENNReal) E) :
    (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) E) v).comp
        (((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.single ℝ E i)) =
      InnerProductSpace.toDualMap ℝ (E i) (v i) := by
  ext d
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply]
  change inner ℝ v (WithLp.toLp (2 : ENNReal) (Pi.single i d)) = inner ℝ (v i) d
  rw [PiLp.toLp_single, PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp
