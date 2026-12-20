/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.PNat.Defs

/-!
# Singular systems for compact Hilbert space operators

A singular system pairs a Hilbert basis of the orthogonal complement of the
kernel with one of the closure of the range. The operator and its adjoint
map the paired vectors to one another after scaling by positive, nonincreasing
singular values. The index set can be finite or countably infinite.

Infinite-dimensional range forces an infinite system, and compactness forces
the singular values of an infinite system to tend to zero. An ordered
orthonormal eigenbasis of the normal operator on the kernel complement gives
an infinite singular system when its eigenvalues are positive. The singular
values are the positive square roots of those eigenvalues.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

@[expose] public section

open Filter
open scoped Topology

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- A singular system for a compact operator `K : H₁ →L[𝕜] H₂` is ordered
countable data of right singular vectors, singular values, and left singular vectors, indexed by
an initial segment of `ℕ∞`, such that the right singular vectors form a Hilbert basis of `K.kerᗮ`,
the left singular vectors form a Hilbert basis of `K.range.topologicalClosure`, the singular values
are positive and nonincreasing, and `K` and `K†` intertwine the two bases by those singular
values. -/
structure SingularSystem (K : H₁ →L[𝕜] H₂) where
  /-- The length of the ordered singular data, viewed as an initial segment of `ℕ∞`. -/
  length : ℕ∞
  /-- The left singular vectors indexed by `j < length` form a Hilbert basis of
  `K.range.topologicalClosure`. -/
  leftBasis : HilbertBasis {j : ℕ∞ // j < length} 𝕜 K.range.topologicalClosure
  /-- The right singular vectors indexed by `j < length` form a Hilbert basis of `K.kerᗮ`. -/
  rightBasis : HilbertBasis {j : ℕ∞ // j < length} 𝕜 K.kerᗮ
  /-- The singular value attached to each index. -/
  singularValue : {j : ℕ∞ // j < length} → ℝ
  /-- The operator underlying a singular system is compact. -/
  isCompact : IsCompactOperator K
  /-- Every singular value is positive. -/
  singularValue_pos : ∀ j, 0 < singularValue j
  /-- The singular values are nonincreasing in the index order. -/
  singularValue_antitone : Antitone singularValue
  /-- `K` sends each right singular vector to the corresponding scaled left singular vector. -/
  map_right :
    ∀ j, K (rightBasis j : H₁) = (singularValue j : 𝕜) • (leftBasis j : H₂)
  /-- `K†` sends each left singular vector to the corresponding scaled right singular vector. -/
  adjoint_map_left :
    ∀ j, K.adjoint (leftBasis j : H₂) = (singularValue j : 𝕜) • (rightBasis j : H₁)

namespace SingularSystem

variable {K : H₁ →L[𝕜] H₂}

/-- The index type of the ordered singular data of a singular system. -/
abbrev Index (S : SingularSystem K) : Type := {j : ℕ∞ // j < S.length}

/-- Every index in `S.Index` lies below `S.length`. -/
theorem index_lt_length (S : SingularSystem K) (j : S.Index) :
    (j : ℕ∞) < S.length := by
  -- The index type is the defining subtype `{j : ℕ∞ // j < S.length}`.
  exact j.2

/-- The operator of a singular system is compact, its singular values are positive and antitone,
and the operator and its adjoint map each basis vector to its scaled partner. -/
theorem spec (S : SingularSystem K) :
    IsCompactOperator K ∧
      (∀ j : S.Index, 0 < S.singularValue j) ∧
      Antitone S.singularValue ∧
      (∀ j : S.Index,
        K (S.rightBasis j : H₁) = (S.singularValue j : 𝕜) • (S.leftBasis j : H₂)) ∧
      (∀ j : S.Index,
        K.adjoint (S.leftBasis j : H₂) = (S.singularValue j : 𝕜) • (S.rightBasis j : H₁)) := by
  -- This simply repackages the structure fields that are not already basis data.
  exact
    ⟨S.isCompact, S.singularValue_pos, S.singularValue_antitone, S.map_right,
      S.adjoint_map_left⟩

/-- If `S.length = ⊤`, every natural number determines an index of `S`. -/
theorem nat_lt_length_of_length_eq_top
    (S : SingularSystem K) (h_length : S.length = ⊤) (n : ℕ) :
    (n : ℕ∞) < S.length := by
  -- After rewriting `S.length` to `⊤`, this is the standard `ENat` bound on natural casts.
  rw [h_length]
  exact ENat.natCast_lt_top n

/-- If `S.length = ⊤`, the natural number `n` determines the corresponding index of `S`. -/
def natIndex (S : SingularSystem K) (h_length : S.length = ⊤) (n : ℕ) : S.Index :=
  ⟨(n : ℕ∞), nat_lt_length_of_length_eq_top S h_length n⟩

/-- The underlying extended natural of the canonical index of `n` is `n`. -/
@[simp] theorem coe_natIndex
    (S : SingularSystem K) (h_length : S.length = ⊤) (n : ℕ) :
    (S.natIndex h_length n : ℕ∞) = n := by
  rfl

/-- In an infinite singular system, the canonical indices are strictly increasing. -/
theorem natIndex_strictMono
    (S : SingularSystem K) (h_length : S.length = ⊤) :
    StrictMono (S.natIndex h_length) := by
  intro m n hmn
  -- The subtype order is inherited from `ℕ∞`, and natural casts preserve strict inequalities.
  exact ENat.natCast_lt_natCast.mpr hmn

noncomputable section RealIndex

universe u₁ u₂

variable {H₁ : Type u₁} {H₂ : Type u₂}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- In an infinite singular system, a positive index selects the mode at its
zero-based natural predecessor. -/
def positiveIndex (S : SingularSystem K) (h_length : S.length = ⊤) :
    ℕ+ → S.Index :=
  fun i ↦ S.natIndex h_length i.natPred

/-- The internal index of positive mode `i` is the natural index of `i.natPred`. -/
@[simp] theorem positiveIndex_apply
    (S : SingularSystem K) (h_length : S.length = ⊤) (i : ℕ+) :
    S.positiveIndex h_length i = S.natIndex h_length i.natPred := rfl

/-- The positive index `1` selects the first singular mode, at natural index `0`. -/
@[simp] theorem positiveIndex_one
    (S : SingularSystem K) (h_length : S.length = ⊤) :
    S.positiveIndex h_length 1 = S.natIndex h_length 0 := rfl

/-- The positive successor of `n` selects the singular mode at natural index `n`. -/
@[simp] theorem positiveIndex_succPNat
    (S : SingularSystem K) (h_length : S.length = ⊤) (n : ℕ) :
    S.positiveIndex h_length n.succPNat = S.natIndex h_length n := by
  rw [positiveIndex_apply, Nat.natPred_succPNat]

/-- The singular values of an infinite singular system form a sequence indexed by
positive integers, with `1` corresponding to the first singular mode. -/
def singularValueSequence (S : SingularSystem K) (h_length : S.length = ⊤) :
    ℕ+ → ℝ :=
  fun i ↦ S.singularValue (S.positiveIndex h_length i)

/-- The one-based singular value at `i` is the stored value at natural index
`i.natPred`. -/
@[simp] theorem singularValueSequence_apply
    (S : SingularSystem K) (h_length : S.length = ⊤) (i : ℕ+) :
    S.singularValueSequence h_length i = S.singularValue (S.natIndex h_length i.natPred) := rfl

end RealIndex

/-- Finite singular length makes the singular-index type finite. -/
theorem finiteIndexOfLengthNeTop
    (S : SingularSystem K) (h_length : S.length ≠ ⊤) :
    Finite S.Index := by
  rcases ENat.ne_top_iff_exists.mp h_length with ⟨n, hn⟩
  have hfinite : Finite {j : ℕ∞ // j < (n : ℕ∞)} := by
    -- Rewrite the `ℕ∞`-subtype to the finite initial segment `{m : ℕ // m < n}`.
    let e : {j : ℕ∞ // j < (n : ℕ∞)} ≃ {m : ℕ // m < n} :=
      { toFun := fun j =>
          ⟨ENat.lift (j : ℕ∞) (lt_of_lt_of_le j.2 le_top), ENat.lift_lt_iff.mpr j.2⟩
        invFun := fun m => ⟨(m : ℕ∞), ENat.natCast_lt_natCast.mpr m.2⟩
        left_inv := by
          intro j
          exact Subtype.ext (ENat.natCast_lift (j : ℕ∞) (lt_of_lt_of_le j.2 le_top))
        right_inv := by
          intro m
          exact Subtype.ext (ENat.lift_natCast _) }
    exact Finite.of_equiv {m : ℕ // m < n} e.symm
  simpa only [Index, ← hn] using hfinite

/-- Finite singular length forces
`K.range.topologicalClosure` to be finite-dimensional. -/
theorem finiteDimensional_rangeClosure_of_length_ne_top
    (S : SingularSystem K) (h_length : S.length ≠ ⊤) :
    FiniteDimensional 𝕜 K.range.topologicalClosure := by
  -- A finite Hilbert basis upgrades to a finite orthonormal basis, hence to a basis.
  have hFinite := S.finiteIndexOfLengthNeTop h_length
  let indexFintype := @Fintype.ofFinite S.Index hFinite
  let orthonormalBasis := @HilbertBasis.toOrthonormalBasis _ _ _ _ _ _ indexFintype S.leftBasis
  let basis := @OrthonormalBasis.toBasis _ _ _ _ _ _ indexFintype orthonormalBasis
  exact @Module.Basis.finiteDimensional_of_finite _ _ _ _ _ _ hFinite basis

/-- If `K.range.topologicalClosure` is infinite-dimensional, the singular data are indexed by all
natural numbers, i.e. `S.length = ⊤`. -/
theorem length_eq_top_of_infiniteRange
    (S : SingularSystem K)
    (h_infinite : ¬ FiniteDimensional 𝕜 K.range.topologicalClosure) :
    S.length = ⊤ := by
  by_contra h_length
  -- Finite singular length would give a finite basis for the closed range.
  exact h_infinite (S.finiteDimensional_rangeClosure_of_length_ne_top h_length)

/-- Distinct canonically indexed right singular vectors satisfy a Pythagorean
distance formula after applying `K`. -/
theorem norm_sub_map_natIndex_sq
    (S : SingularSystem K)
    (h_length : S.length = ⊤) {m n : ℕ} (h_ne : m ≠ n) :
    ‖K (S.rightBasis (S.natIndex h_length m) : H₁) -
        K (S.rightBasis (S.natIndex h_length n) : H₁)‖ *
      ‖K (S.rightBasis (S.natIndex h_length m) : H₁) -
        K (S.rightBasis (S.natIndex h_length n) : H₁)‖ =
      S.singularValue (S.natIndex h_length m) * S.singularValue (S.natIndex h_length m) +
        S.singularValue (S.natIndex h_length n) * S.singularValue (S.natIndex h_length n) := by
  let jm := S.natIndex h_length m
  let jn := S.natIndex h_length n
  have h_idx : jm ≠ jn := by
    intro h_eq
    apply h_ne
    exact (S.natIndex_strictMono h_length).injective h_eq
  have hm_norm : ‖(S.leftBasis jm : H₂)‖ = 1 := by
    simpa using S.leftBasis.orthonormal.norm_eq_one jm
  have hn_norm : ‖(S.leftBasis jn : H₂)‖ = 1 := by
    simpa using S.leftBasis.orthonormal.norm_eq_one jn
  have h_inner : inner 𝕜 (S.leftBasis jm : H₂) (S.leftBasis jn : H₂) = 0 := by
    exact S.leftBasis.orthonormal.2 h_idx
  -- Rewrite the images using the singular-system identities.
  rw [S.map_right jm, S.map_right jn]
  -- The scaled left singular vectors remain orthogonal, so the norm square splits.
  have h_scaled :
      inner 𝕜 ((S.singularValue jm : 𝕜) • (S.leftBasis jm : H₂))
          (-((S.singularValue jn : 𝕜) • (S.leftBasis jn : H₂))) = 0 := by
    rw [inner_neg_right, inner_smul_left, inner_smul_right, h_inner]
    simp
  have h_pythagorean :
      ‖((S.singularValue jm : 𝕜) • (S.leftBasis jm : H₂)) +
          -((S.singularValue jn : 𝕜) • (S.leftBasis jn : H₂))‖ *
        ‖((S.singularValue jm : 𝕜) • (S.leftBasis jm : H₂)) +
            -((S.singularValue jn : 𝕜) • (S.leftBasis jn : H₂))‖ =
      ‖(S.singularValue jm : 𝕜) • (S.leftBasis jm : H₂)‖ *
        ‖(S.singularValue jm : 𝕜) • (S.leftBasis jm : H₂)‖ +
      ‖-((S.singularValue jn : 𝕜) • (S.leftBasis jn : H₂))‖ *
        ‖-((S.singularValue jn : 𝕜) • (S.leftBasis jn : H₂))‖ := by
    exact
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
        ((S.singularValue jm : 𝕜) • (S.leftBasis jm : H₂))
        (-((S.singularValue jn : 𝕜) • (S.leftBasis jn : H₂)))
        h_scaled
  simpa [sub_eq_add_neg, hm_norm, hn_norm, norm_smul, norm_neg, RCLike.norm_ofReal,
    Real.norm_of_nonneg (S.singularValue_pos jm).le,
    Real.norm_of_nonneg (S.singularValue_pos jn).le] using h_pythagorean

/-- Under the infinite-length hypothesis, the singular values along the canonical `ℕ`-indexed
sequence `n ↦ S.natIndex h_length n` tend to `0`. -/
theorem tendsto_zero_of_length_eq_top
    (S : SingularSystem K)
    (h_length : S.length = ⊤) :
    Tendsto (fun n : ℕ ↦ S.singularValue (S.natIndex h_length n)) Filter.atTop (𝓝 0) := by
  let s : ℕ → ℝ := S.singularValue ∘ S.natIndex h_length
  let x : ℕ → H₂ := fun n => K (S.rightBasis (S.natIndex h_length n) : H₁)
  have hs_antitone : Antitone s := by
    -- The natural-number indexing inherits the singular-value monotonicity from `S.Index`.
    exact S.singularValue_antitone.comp_monotone (S.natIndex_strictMono h_length).monotone
  have hcompactImage : IsCompact (closure (K '' Metric.closedBall (0 : H₁) 1)) := by
    -- Compactness of `K` makes the image of the unit closed ball relatively compact.
    simpa using S.isCompact.isCompact_closure_image_closedBall 1
  have hx_mem : ∀ n, x n ∈ closure (K '' Metric.closedBall (0 : H₁) 1) := by
    intro n
    -- Each right singular vector has norm `1`, hence lies in the unit closed ball.
    refine subset_closure ?_
    refine ⟨(S.rightBasis (S.natIndex h_length n) : H₁), ?_, rfl⟩
    have hnorm : ‖(S.rightBasis (S.natIndex h_length n) : H₁)‖ = 1 := by
      exact S.rightBasis.orthonormal.norm_eq_one (S.natIndex h_length n)
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    simp [hnorm]
  obtain ⟨y, _, φ, hφ_mono, hφ_tendsto⟩ := hcompactImage.tendsto_subseq hx_mem
  have hφsucc_tendsto : Tendsto (fun n : ℕ ↦ x (φ (n + 1))) atTop (𝓝 y) := by
    -- Shifting a convergent subsequence preserves its limit.
    exact hφ_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiffNorm : Tendsto (fun n : ℕ ↦ ‖x (φ n) - x (φ (n + 1))‖) atTop (𝓝 0) := by
    -- Consecutive terms of a convergent subsequence have vanishing differences.
    simpa using (hφ_tendsto.sub hφsucc_tendsto).norm
  have hsubseq_zero : Tendsto (fun n : ℕ ↦ s (φ n)) atTop (𝓝 0) := by
    -- Pythagorean separation bounds each singular value by a difference of subsequence terms.
    refine squeeze_zero (fun n => le_of_lt (S.singularValue_pos _)) ?_ hdiffNorm
    intro n
    have hsq :
        ‖x (φ n) - x (φ (n + 1))‖ * ‖x (φ n) - x (φ (n + 1))‖ =
          s (φ n) * s (φ n) + s (φ (n + 1)) * s (φ (n + 1)) := by
      simpa [s, x] using
        S.norm_sub_map_natIndex_sq h_length (m := φ n) (n := φ (n + 1))
          (by exact (hφ_mono (Nat.lt_succ_self n)).ne)
    have hpos₁ : 0 < s (φ n) := S.singularValue_pos _
    have hpos₂ : 0 < s (φ (n + 1)) := S.singularValue_pos _
    exact (mul_self_le_mul_self_iff hpos₁.le (norm_nonneg _)).mpr <| by
      rw [hsq]
      exact le_add_of_nonneg_right (mul_nonneg hpos₂.le hpos₂.le)
  -- An antitone real sequence is determined by any subsequence with the candidate limit.
  exact (tendsto_iff_tendsto_subseq_of_antitone hs_antitone hφ_mono.tendsto_atTop).2
    hsubseq_zero

/-- If a compact operator `K` has a natural-number-indexed orthonormal eigenfamily of
`K.adjoint.comp K` with dense span in `K.kerᗮ` and positive, nonincreasing real eigenvalues,
then `K` admits a singular system indexed by all of `ℕ`. At each natural index its right
singular vector is the given eigenvector and its singular value is the positive square root
of the corresponding eigenvalue. -/
theorem exists_of_adjoint_comp_self_eigenbasis
    (K : H₁ →L[𝕜] H₂) (eigenvalue : ℕ → ℝ) (v : ℕ → K.kerᗮ)
    (hK : IsCompactOperator K)
    (hv_orthonormal : Orthonormal 𝕜 v)
    (hv_dense : ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure)
    (h_eigen : ∀ n, (K.adjoint.comp K) (v n : H₁) = (eigenvalue n : 𝕜) • (v n : H₁))
    (h_eigenvalue_pos : ∀ n, 0 < eigenvalue n)
    (h_eigenvalue_antitone : Antitone eigenvalue) :
    ∃ (S : SingularSystem K) (h_length : S.length = ⊤),
      (∀ n : ℕ, S.singularValue (S.natIndex h_length n) = Real.sqrt (eigenvalue n)) ∧
        ∀ n : ℕ, S.rightBasis (S.natIndex h_length n) = v n := by
  classical
  let ι : Type := {j : ℕ∞ // j < (⊤ : ℕ∞)}
  let rightFamilyTop : ι → K.kerᗮ := v ∘ fun j : ι => j.1.toNat
  let singularValueTop : ι → ℝ := fun j => Real.sqrt (eigenvalue j.1.toNat)
  have hindex_injective : Function.Injective (fun j : ι ↦ j.1.toNat) := by
    intro i j hij
    apply Subtype.ext
    -- Two `ℕ∞` indices below `⊤` agree once their `toNat` values agree.
    exact
      (ENat.natCast_toNat (ne_of_lt i.2)).symm.trans <|
        (congrArg (fun n : ℕ => (n : ℕ∞)) hij).trans (ENat.natCast_toNat (ne_of_lt j.2))
  -- Reindex the given orthonormal eigenfamily to the `ℕ∞`-initial-segment index used by
  -- `SingularSystem`.
  have hright_orthonormal : Orthonormal 𝕜 rightFamilyTop := by
    -- Composing the given orthonormal family with the injective `toNat` reindexing keeps it
    -- orthonormal.
    simpa [rightFamilyTop, Function.comp_def] using
      hv_orthonormal.comp (fun j : ι ↦ j.1.toNat) hindex_injective
  have hright_range : Set.range rightFamilyTop = Set.range v := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.1.toNat, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n, ENat.natCast_lt_top n⟩, rfl⟩
  have hright_dense : ⊤ ≤ (Submodule.span 𝕜 (Set.range rightFamilyTop)).topologicalClosure := by
    simpa [hright_range] using hv_dense
  have hright_orthogonal_bot : (Submodule.span 𝕜 (Set.range rightFamilyTop))ᗮ = ⊥ := by
    -- The dense right span has trivial orthogonal complement.
    rw [← Submodule.topologicalClosure_eq_top_iff]
    exact le_antisymm le_top hright_dense
  -- The positive eigenvalues produce the positive singular values and the inverse scalars needed
  -- to normalize `K (v_j)`.
  have hsingular_pos : ∀ j : ι, 0 < singularValueTop j := by
    intro j
    simpa [singularValueTop] using Real.sqrt_pos.2 (h_eigenvalue_pos j.1.toNat)
  have hsingular_ne : ∀ j : ι, (singularValueTop j : 𝕜) ≠ 0 := by
    intro j
    exact_mod_cast (hsingular_pos j).ne'
  have hsingular_sq : ∀ j : ι, ((singularValueTop j : 𝕜) ^ 2) = (eigenvalue j.1.toNat : 𝕜) := by
    intro j
    -- The singular values are the positive square roots of the given eigenvalues.
    simpa [singularValueTop] using
      congrArg (fun r : ℝ => (r : 𝕜)) <|
        Real.sq_sqrt (le_of_lt (h_eigenvalue_pos j.1.toNat))
  have hleft_mem :
      ∀ j : ι,
        ((singularValueTop j : 𝕜)⁻¹ • K (rightFamilyTop j : H₁)) ∈ K.range.topologicalClosure := by
      intro j
      -- Each normalized image still lies in the closed range because the closed range is a
      -- submodule.
      exact
        K.range.topologicalClosure.smul_mem ((singularValueTop j : 𝕜)⁻¹)
          (subset_closure ⟨(rightFamilyTop j : H₁), rfl⟩)
  let leftFamilyTop : ι → K.range.topologicalClosure := fun j =>
    ⟨(singularValueTop j : 𝕜)⁻¹ • K (rightFamilyTop j : H₁), hleft_mem j⟩
  -- The normalized image vectors satisfy the two singular-vector identities.
  have hmap_right :
      ∀ j : ι, K (rightFamilyTop j : H₁) = (singularValueTop j : 𝕜) • (leftFamilyTop j : H₂) := by
    intro j
    have hs_ne := hsingular_ne j
    calc
      K (rightFamilyTop j : H₁)
          =
            (singularValueTop j : 𝕜) •
              ((singularValueTop j : 𝕜)⁻¹ • K (rightFamilyTop j : H₁)) := by
              simp [hs_ne]
      _ = (singularValueTop j : 𝕜) • (leftFamilyTop j : H₂) := rfl
  have hmap_left :
      ∀ j : ι,
        K.adjoint (leftFamilyTop j : H₂) = (singularValueTop j : 𝕜) • (rightFamilyTop j : H₁) := by
    intro j
    have hs_ne := hsingular_ne j
    calc
      K.adjoint (leftFamilyTop j : H₂)
          = (singularValueTop j : 𝕜)⁻¹ • K.adjoint (K (rightFamilyTop j : H₁)) := by
              simp [leftFamilyTop]
      _ = (singularValueTop j : 𝕜)⁻¹ • ((eigenvalue j.1.toNat : 𝕜) • (rightFamilyTop j : H₁)) := by
            rw [show K.adjoint (K (rightFamilyTop j : H₁)) =
                (eigenvalue j.1.toNat : 𝕜) • (rightFamilyTop j : H₁) by
                  simpa [rightFamilyTop, Function.comp_def] using h_eigen j.1.toNat]
      _ = (((singularValueTop j : 𝕜)⁻¹ * (eigenvalue j.1.toNat : 𝕜)) : 𝕜) •
            (rightFamilyTop j : H₁) := by
            rw [smul_smul]
      _ = (singularValueTop j : 𝕜) • (rightFamilyTop j : H₁) := by
            rw [← hsingular_sq j]
            simp [pow_two, hs_ne]
  have hscaled_left :
      ∀ j : ι, (singularValueTop j : 𝕜) • (leftFamilyTop j : H₂) = K (rightFamilyTop j : H₁) := by
    intro j
    simpa using (hmap_right j).symm
  have hinner_map_right :
      ∀ i j : ι,
        inner 𝕜 (leftFamilyTop i : H₂) (K (rightFamilyTop j : H₁)) =
          (singularValueTop j : 𝕜) * inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop j : H₂) := by
    intro i j
    calc
      inner 𝕜 (leftFamilyTop i : H₂) (K (rightFamilyTop j : H₁))
          = inner 𝕜 (leftFamilyTop i : H₂) ((singularValueTop j : 𝕜) • (leftFamilyTop j : H₂)) := by
              rw [hmap_right j]
      _ = (singularValueTop j : 𝕜) * inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop j : H₂) := by
            rw [inner_smul_right]
  -- The singular-vector identities transport orthonormality from the right family to the left
  -- family.
  have hinner_relation :
      ∀ i j : ι,
        (singularValueTop j : 𝕜) * inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop j : H₂) =
          (singularValueTop i : 𝕜) * inner 𝕜 (rightFamilyTop i : H₁) (rightFamilyTop j : H₁) := by
    intro i j
    calc
      (singularValueTop j : 𝕜) * inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop j : H₂)
          = inner 𝕜 (leftFamilyTop i : H₂) (K (rightFamilyTop j : H₁)) := by
              simpa using (hinner_map_right i j).symm
      _ = inner 𝕜 (leftFamilyTop i : H₂) (K (rightFamilyTop j : H₁)) := by
            rfl
      _ = inner 𝕜 (K.adjoint (leftFamilyTop i : H₂)) (rightFamilyTop j : H₁) := by
            rw [K.adjoint_inner_left]
      _ = inner 𝕜 ((singularValueTop i : 𝕜) • (rightFamilyTop i : H₁)) (rightFamilyTop j : H₁) := by
            rw [hmap_left i]
      _ = (singularValueTop i : 𝕜) * inner 𝕜 (rightFamilyTop i : H₁) (rightFamilyTop j : H₁) := by
            simp [inner_smul_left]
  have hleft_orthonormal : Orthonormal 𝕜 leftFamilyTop := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      have hright_self :
          inner 𝕜 (rightFamilyTop i : H₁) (rightFamilyTop i : H₁) = (1 : 𝕜) := by
        simpa using orthonormal_iff_ite.mp hright_orthonormal i i
      have hdiag :
          (singularValueTop i : 𝕜) * inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop i : H₂) =
            (singularValueTop i : 𝕜) * (1 : 𝕜) := by
        have hdiag' := hinner_relation i i
        rwa [hright_self] at hdiag'
      have hleft_self :
          inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop i : H₂) = (1 : 𝕜) := by
        exact mul_left_cancel₀ (hsingular_ne i) <| by simpa using hdiag
      simpa using hleft_self
    · have hzero :
        (singularValueTop j : 𝕜) * inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop j : H₂) = 0 := by
          have hright_zero :
              inner 𝕜 (rightFamilyTop i : H₁) (rightFamilyTop j : H₁) = 0 := by
            exact hright_orthonormal.inner_eq_zero hij
          have hzero' := hinner_relation i j
          rwa [hright_zero, mul_zero] at hzero'
      have hleft_zero :
          inner 𝕜 (leftFamilyTop i : H₂) (leftFamilyTop j : H₂) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (hsingular_ne j)
      simpa [hij] using hleft_zero
  -- To see that the left family spans `K.range.topologicalClosure`, kill a vector orthogonal to all
  -- normalized images by first showing its adjoint image is orthogonal to the dense right span.
  have hleft_orthogonal_bot : (Submodule.span 𝕜 (Set.range leftFamilyTop))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy_adjoint_mem : K.adjoint (y : H₂) ∈ K.kerᗮ := by
      -- The adjoint image of a vector in `K.range.topologicalClosure` lies in `K.kerᗮ`.
      rw [K.orthogonal_ker]
      exact subset_closure ⟨(y : H₂), rfl⟩
    let z : K.kerᗮ := ⟨K.adjoint (y : H₂), hy_adjoint_mem⟩
    have hy_right :
        z ∈ (Submodule.span 𝕜 (Set.range rightFamilyTop))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_singleton :
          u ∈ (𝕜 ∙ z)ᗮ := by
        refine (Submodule.span_le.mpr ?_) hu
        intro x hx
        rcases hx with ⟨j, rfl⟩
        exact (Submodule.mem_orthogonal_singleton_iff_inner_left).2 <| by
          -- Orthogonality to `leftFamilyTop` transfers to orthogonality against `K† y`.
          have hyj :
              inner 𝕜 (leftFamilyTop j : K.range.topologicalClosure) y = 0 := by
            exact (Submodule.mem_orthogonal _ _).1 hy _ (Submodule.subset_span (Set.mem_range_self j))
          calc
            inner 𝕜 (rightFamilyTop j : H₁) (z : H₁)
                = inner 𝕜 (K (rightFamilyTop j : H₁)) (y : H₂) := by
                    rw [K.adjoint_inner_right]
            _ = inner 𝕜 ((singularValueTop j : 𝕜) • (leftFamilyTop j : H₂)) (y : H₂) := by
                  rw [hmap_right j]
            _ = star (singularValueTop j : 𝕜) * inner 𝕜 (leftFamilyTop j : H₂) (y : H₂) := by
                  simpa using
                    (inner_smul_left (r := (singularValueTop j : 𝕜))
                      (x := (leftFamilyTop j : H₂)) (y := (y : H₂)))
            _ = 0 := by
                  have hyj' : inner 𝕜 (leftFamilyTop j : H₂) (y : H₂) = 0 := by
                    simpa using hyj
                  rw [hyj']
                  simp
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu_singleton)
    have hy_adjoint_zero : K.adjoint (y : H₂) = 0 := by
      have hz_zero : z ∈ (⊥ : Submodule 𝕜 K.kerᗮ) := by
        simpa [hright_orthogonal_bot] using hy_right
      have hz_eq_zero : z = 0 := by
        simpa using hz_zero
      simpa [z] using congrArg (fun t : K.kerᗮ => (t : H₁)) hz_eq_zero
    have hy_in_ker : (y : H₂) ∈ K.adjoint.ker := by
      simpa [LinearMap.mem_ker] using hy_adjoint_zero
    have hy_in_ker_orth : (y : H₂) ∈ K.adjoint.kerᗮ := by
      simpa [K.adjoint.orthogonal_ker, ContinuousLinearMap.adjoint_adjoint] using y.2
    have hy_zero : (y : H₂) = 0 := by
      have hy_inf : (y : H₂) ∈ K.adjoint.ker ⊓ K.adjoint.kerᗮ := ⟨hy_in_ker, hy_in_ker_orth⟩
      have : (y : H₂) ∈ (⊥ : Submodule 𝕜 H₂) := by
        simpa [Submodule.inf_orthogonal_eq_bot] using hy_inf
      simpa using this
    exact Subtype.ext hy_zero
  -- The reindexed singular values remain antitone because `toNat` preserves order below `⊤`.
  have hsingular_antitone : Antitone singularValueTop := by
    intro i j hij
    apply Real.sqrt_le_sqrt
    exact h_eigenvalue_antitone <| ENat.toNat_le_toNat hij (ne_of_lt j.2)
  let leftBasisTop : HilbertBasis ι 𝕜 K.range.topologicalClosure :=
    HilbertBasis.mkOfOrthogonalEqBot hleft_orthonormal hleft_orthogonal_bot
  let rightBasisTop : HilbertBasis ι 𝕜 K.kerᗮ :=
    HilbertBasis.mk hright_orthonormal hright_dense
  have hrightBasisTop_apply :
      ∀ j : ι, rightBasisTop j = rightFamilyTop j := by
    intro j
    simpa [rightBasisTop] using
      congrArg (fun f : ι → K.kerᗮ => f j) (HilbertBasis.coe_mk hright_orthonormal hright_dense)
  let S : SingularSystem K := {
    length := ⊤
    leftBasis := leftBasisTop
    rightBasis := rightBasisTop
    singularValue := singularValueTop
    isCompact := hK
    singularValue_pos := hsingular_pos
    singularValue_antitone := hsingular_antitone
    map_right := by
      intro j
      simpa [leftBasisTop, rightBasisTop] using hmap_right j
    adjoint_map_left := by
      intro j
      simpa [leftBasisTop, rightBasisTop] using hmap_left j
  }
  refine ⟨S, rfl, ?_, ?_⟩
  · intro n
    simp [S, singularValueTop]
  · intro n
    have hidx :
        ContinuousLinearMap.SingularSystem.natIndex S rfl n = (⟨n, ENat.natCast_lt_top n⟩ : ι) := by
      apply Subtype.ext
      simpa using (ContinuousLinearMap.SingularSystem.coe_natIndex S rfl n)
    calc
      S.rightBasis (ContinuousLinearMap.SingularSystem.natIndex S rfl n)
          = rightBasisTop (ContinuousLinearMap.SingularSystem.natIndex S rfl n) := by
              rfl
      _ = rightBasisTop ⟨n, ENat.natCast_lt_top n⟩ := by
            rw [hidx]
      _ = rightFamilyTop ⟨n, ENat.natCast_lt_top n⟩ := hrightBasisTop_apply _
      _ = v n := by
            simp [rightFamilyTop]

end SingularSystem

end ContinuousLinearMap
