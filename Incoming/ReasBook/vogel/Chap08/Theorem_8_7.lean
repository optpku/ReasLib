/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.Conjugate.Optimizer

/-!
# Local gradients of restricted conjugates in Euclidean space

A finite local representation yields a real-valued identity, and an admissible
maximizing inverse branch gives the gradient of the real part of the conjugate.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace VariationalRegularization

variable {d : ℕ}

/-- Helper for Theorem 8.7: the `EReal` representation from `hrepr` becomes a
real-valued neighborhood identity after applying `EReal.toReal`. -/
lemma eventually_toReal_conjugateRepresentation
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F :
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hrepr : ∀ᶠ y in 𝓝 (F x₀),
      ConvexAnalysis.conjugateFunctional C φ y =
        ((inner ℝ (F.symm y) y - φ (F.symm y) : ℝ) : EReal)) :
    ∀ᶠ y in 𝓝 (F x₀),
      (ConvexAnalysis.conjugateFunctional C φ y).toReal = inner ℝ (F.symm y) y - φ (F.symm y) := by
  -- Apply `EReal.toReal` to the local identity; the right-hand side is already a real coercion.
  filter_upwards [hrepr] with y hy
  rw [hy]
  simpa using (EReal.toReal_coe (inner ℝ (F.symm y) y - φ (F.symm y)))

/- vogel | Chap08.Theorem_8_7 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_7
thm_8_7 (Theorem 8.7). If `x₀ ∈ C`, `φ` is differentiable near `x₀` with
local gradient map `F`, `F` has a local inverse branch near `x₀`, and near
`F x₀` that inverse branch lies in `C` and attains the conjugate functional,
then near `F x₀`
the real-valued local representative of `conjugateFunctional C φ` is Fréchet
differentiable with gradient `F.symm y`. The local `EReal` representation
supplied by `hrepr` already guarantees the finiteness needed to pass to
`.toReal`. -/
#check (_root_.ConvexAnalysis.eventually_hasGradientAt_conjugateFunctionalToReal_of_localOptimizer :
  ∀ {d : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)),
    x₀ ∈ C →
    x₀ ∈ F.source →
    (∀ᶠ x in 𝓝 x₀, HasGradientAt φ (F x) x) →
    (∀ᶠ y in 𝓝 (F x₀), F.symm y ∈ C) →
    (∀ᶠ y in 𝓝 (F x₀),
      ConvexAnalysis.conjugateFunctional C φ y =
        ((inner ℝ (F.symm y) y - φ (F.symm y) : ℝ) : EReal)) →
    ∀ᶠ y in 𝓝 (F x₀),
      HasGradientAt (fun z ↦ (ConvexAnalysis.conjugateFunctional C φ z).toReal) (F.symm y) y)

end VariationalRegularization
