/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.SingularSystem

/-!
# Vogel, Definition 2.15

The canonical singular-system interface gives the ordered singular data of a compact operator.
The natural-indexed convergence theorem records equation (2.18).
-/

open Filter
open scoped Topology

universe u v w

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/- vogel | Chap02.Definition_2_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_15
Definition 2.15. A singular system for a compact operator `K : H₁ →L[𝕜] H₂` is ordered
countable data of right singular vectors, singular values, and left singular vectors, indexed by
an initial segment of `ℕ∞`, such that the right singular vectors form a Hilbert basis of `K.kerᗮ`,
the left singular vectors form a Hilbert basis of `K.range.topologicalClosure`, the singular values
are positive and nonincreasing, and `K` and `K†` intertwine the two bases by those singular
values.
-/
#check (_root_.ContinuousLinearMap.SingularSystem :
  (K : H₁ →L[𝕜] H₂) → Type (max u (max v w)))

variable {K : H₁ →L[𝕜] H₂}

/- The ordered singular data are indexed by a strict initial segment of the extended naturals. -/
#check (_root_.ContinuousLinearMap.SingularSystem.Index :
  _root_.ContinuousLinearMap.SingularSystem K → Type)

#check (_root_.ContinuousLinearMap.SingularSystem.index_lt_length :
  ∀ (S : _root_.ContinuousLinearMap.SingularSystem K) (j : S.Index), (j : ℕ∞) < S.length)

/- The basis fields encode the two Hilbert-basis clauses. The specification packages compactness,
positivity, monotonicity, and the identities for the operator and its adjoint. -/
#check (_root_.ContinuousLinearMap.SingularSystem.spec :
  ∀ S : _root_.ContinuousLinearMap.SingularSystem K,
    IsCompactOperator K ∧
      (∀ j : S.Index, 0 < S.singularValue j) ∧
      Antitone S.singularValue ∧
      (∀ j : S.Index,
        K (S.rightBasis j : H₁) = (S.singularValue j : 𝕜) • (S.leftBasis j : H₂)) ∧
      (∀ j : S.Index,
        K.adjoint (S.leftBasis j : H₂) = (S.singularValue j : 𝕜) • (S.rightBasis j : H₁)))

/- At infinite length every natural number gives a canonical singular index. -/
#check (_root_.ContinuousLinearMap.SingularSystem.nat_lt_length_of_length_eq_top :
  ∀ S : _root_.ContinuousLinearMap.SingularSystem K, S.length = ⊤ → ∀ n : ℕ, (n : ℕ∞) < S.length)

#check (_root_.ContinuousLinearMap.SingularSystem.natIndex :
  ∀ S : _root_.ContinuousLinearMap.SingularSystem K, S.length = ⊤ → ℕ → S.Index)

#check (_root_.ContinuousLinearMap.SingularSystem.coe_natIndex :
  ∀ (S : _root_.ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) (n : ℕ),
    (S.natIndex h_length n : ℕ∞) = n)

#check (_root_.ContinuousLinearMap.SingularSystem.natIndex_strictMono :
  ∀ (S : _root_.ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤),
    StrictMono (S.natIndex h_length))

/- Finite singular length makes the index type finite and the closed range finite-dimensional. -/
#check (_root_.ContinuousLinearMap.SingularSystem.finiteIndexOfLengthNeTop :
  ∀ S : _root_.ContinuousLinearMap.SingularSystem K, S.length ≠ ⊤ → Finite S.Index)

#check (_root_.ContinuousLinearMap.SingularSystem.finiteDimensional_rangeClosure_of_length_ne_top :
  ∀ S : _root_.ContinuousLinearMap.SingularSystem K,
    S.length ≠ ⊤ → FiniteDimensional 𝕜 K.range.topologicalClosure)

#check (_root_.ContinuousLinearMap.SingularSystem.length_eq_top_of_infiniteRange :
  ∀ S : _root_.ContinuousLinearMap.SingularSystem K,
    (¬ FiniteDimensional 𝕜 K.range.topologicalClosure) → S.length = ⊤)

/- Distinct canonical singular vectors satisfy a Pythagorean distance formula after applying K. -/
#check (_root_.ContinuousLinearMap.SingularSystem.norm_sub_map_natIndex_sq :
  ∀ (S : _root_.ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤) {m n : ℕ},
    m ≠ n →
    ‖K (S.rightBasis (S.natIndex h_length m) : H₁) -
        K (S.rightBasis (S.natIndex h_length n) : H₁)‖ *
      ‖K (S.rightBasis (S.natIndex h_length m) : H₁) -
        K (S.rightBasis (S.natIndex h_length n) : H₁)‖ =
      S.singularValue (S.natIndex h_length m) * S.singularValue (S.natIndex h_length m) +
        S.singularValue (S.natIndex h_length n) * S.singularValue (S.natIndex h_length n))

/- Equation (2.18). At infinite length the natural-indexed singular values tend to zero. -/
#check (_root_.ContinuousLinearMap.SingularSystem.tendsto_zero_of_length_eq_top :
  ∀ (S : _root_.ContinuousLinearMap.SingularSystem K) (h_length : S.length = ⊤),
    Tendsto (fun n : ℕ ↦ S.singularValue (S.natIndex h_length n)) Filter.atTop (𝓝 0))
