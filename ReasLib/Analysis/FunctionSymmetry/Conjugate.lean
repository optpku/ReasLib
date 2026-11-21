module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.FunctionSymmetry.SymmetricFunction
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace conjugate_function

/-- Orthogonal precomposition preserves the range of the conjugate integrand after transporting
the dual coordinate vector by the same orthogonal matrix. -/
private lemma conjugate_integrand_range_precompose_orthogonal_eq
    (A : Matrix.orthogonalGroup ι ℝ) (f : (ι → ℝ) → EReal)
    (y : ι → ℝ) :
    Set.range
        (fun x : ι → ℝ ↦
          (((dotProductEquiv ℝ ι y) x : ℝ) : EReal) - f (A • x)) =
      Set.range
        (fun z : ι → ℝ ↦
          (((dotProductEquiv ℝ ι (A • y)) z : ℝ) : EReal) - f z) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨A • x, ?_⟩
    simp only
    have hAx : A • x = (A : Matrix ι ι ℝ).mulVec x := rfl
    -- The transpose is the inverse action for the change of variables.
    have hx :
        ((A : Matrix ι ι ℝ).transpose).mulVec (A • x) = x := by
      rw [hAx]
      exact Matrix.orthogonalGroup.transpose_mulVec_mulVec A x
    have hdot :
        (((dotProductEquiv ℝ ι y)
            (((A : Matrix ι ι ℝ).transpose).mulVec (A • x)) : ℝ) :
            EReal) =
          (((dotProductEquiv ℝ ι (A • y)) (A • x) : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ (t : EReal))
        ((Matrix.dotProduct_transpose_mulVec (A : Matrix ι ι ℝ) y (A • x)).trans
          (dotProduct_comm _ _))
    -- Rewrite the transformed pairing back to the original point `x`.
    rw [← hdot, hx]
  · rintro ⟨z, rfl⟩
    refine ⟨((A : Matrix ι ι ℝ).transpose).mulVec z, ?_⟩
    simp only
    have hz : A • (A : Matrix ι ι ℝ).transpose.mulVec z = z := by
      change (A : Matrix ι ι ℝ).mulVec
          (((A : Matrix ι ι ℝ).transpose).mulVec z) = z
      exact Matrix.orthogonalGroup.mulVec_transpose_mulVec A z
    have hdot :
        (((dotProductEquiv ℝ ι y)
            ((A : Matrix ι ι ℝ).transpose.mulVec z) : ℝ) : EReal) =
          (((dotProductEquiv ℝ ι (A • y)) z : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ (t : EReal))
        ((Matrix.dotProduct_transpose_mulVec (A : Matrix ι ι ℝ) y z).trans
          (dotProduct_comm _ _))
    -- The transpose-preimage reproduces the target integrand exactly.
    rw [hdot, hz]

/-- Precomposing an arbitrary extended-real-valued function by a real orthogonal matrix
transports its Fenchel conjugate coordinate by the same matrix. -/
theorem precompose_orthogonal_eq
    (A : Matrix.orthogonalGroup ι ℝ) (f : (ι → ℝ) → EReal)
    (y : ι → ℝ) :
    conjugate_function (fun x : ι → ℝ ↦ f (A • x))
        (dotProductEquiv ℝ ι y) =
      conjugate_function f (dotProductEquiv ℝ ι (A • y)) := by
  -- Unfold the conjugate and replace the defining range by the orthogonal change of variables.
  rw [conjugate_function_apply, conjugate_function_apply,
    conjugate_integrand_range_precompose_orthogonal_eq]

end conjugate_function

/-- If a function on a finite real coordinate space is symmetric with respect to a family of
orthogonal matrices, its Fenchel conjugate, viewed through `dotProductEquiv`, is invariant under
every matrix in that family. -/
theorem conjugate_function_eq_conjugate_function_orthogonal_mulVec
    (𝒜 : Set (Matrix.orthogonalGroup ι ℝ)) (f : (ι → ℝ) → EReal)
    (hf : IsSymmetricFunction 𝒜 f) :
    ∀ A : Matrix.orthogonalGroup ι ℝ, A ∈ 𝒜 →
      ∀ y : ι → ℝ,
        conjugate_function f (dotProductEquiv ℝ ι (A • y)) =
          conjugate_function f (dotProductEquiv ℝ ι y) := by
  intro A hA y
  have hpre : (fun x : ι → ℝ ↦ f (A • x)) = f := by
    -- Symmetry identifies the orthogonal precomposition of `f` with `f` itself.
    ext x
    exact hf.map_smul A hA x
  calc
    conjugate_function f (dotProductEquiv ℝ ι (A • y)) =
        conjugate_function (fun x : ι → ℝ ↦ f (A • x))
          (dotProductEquiv ℝ ι y) := by
          symm
          exact conjugate_function.precompose_orthogonal_eq A f y
    _ = conjugate_function f (dotProductEquiv ℝ ι y) := by
          rw [hpre]

