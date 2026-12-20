/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/qinz1yang/differential-geometry
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin

/-!
# Eigenvalue comparison on a subspace

For symmetric operators `T` and `U` on an `N`-dimensional real or complex inner
product space, suppose the quadratic form of `T` is bounded above by
that of `U` on a subspace `S`. If `N + j ≤ dim S + i`, then the
`i`-th decreasing eigenvalue of `T` is at most the `j`-th decreasing
eigenvalue of `U`, with indices starting at zero. The dimension condition
ensures a nonzero vector in the intersection of `S` and the two spectral
subspaces used for comparison.
-/

public section

namespace LinearMap.IsSymmetric

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {N : ℕ}

/-- Coordinates outside a set of orthonormal basis indices vanish on the span of that set. -/
private theorem repr_eq_zero_of_mem_span (b : OrthonormalBasis (Fin N) 𝕜 E)
    (s : Finset (Fin N)) {x : E}
    (hx : x ∈ Submodule.span 𝕜 (Set.range fun k : s => b k)) {k : Fin N} (hk : k ∉ s) :
    b.repr x k = 0 := by
  have hspan : Submodule.span 𝕜 (Set.range fun l : s => b l) ≤
      LinearMap.ker (innerSL 𝕜 (b k)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have hkl : k ≠ l.val := fun h => hk (h ▸ l.property)
    change ⟪b k, b l⟫_𝕜 = 0
    exact b.inner_eq_zero hkl
  rw [b.repr_apply_apply]
  exact LinearMap.mem_ker.mp (hspan hx)

variable [FiniteDimensional 𝕜 E]

/-- A Hermitian quadratic form is a sum of squared coordinates weighted by its eigenvalues. -/
theorem re_inner_apply_eq_sum {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 = ∑ i, hT.eigenvalues hN i *
      ‖(hT.eigenvectorBasis hN).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hN
  rw [← b.sum_inner_mul_inner x (T x), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.repr_apply_apply (T x), hT.eigenvectorBasis_apply_self_apply,
    mul_left_comm, RCLike.re_ofReal_mul, ← inner_conj_symm, ← b.repr_apply_apply,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- A pointwise lower bound on the spectrum gives a lower bound on the quadratic form. -/
theorem mul_norm_sq_le_re_inner_apply {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) {c : ℝ} (hc : ∀ i, c ≤ hT.eigenvalues hN i) (x : E) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [hT.re_inner_apply_eq_sum hN, ← (hT.eigenvectorBasis hN).repr.norm_map x,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

/-- A pointwise upper bound on the spectrum gives an upper bound on the quadratic form. -/
theorem re_inner_apply_le_mul_norm_sq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) {c : ℝ} (hc : ∀ i, hT.eigenvalues hN i ≤ c) (x : E) :
    RCLike.re ⟪x, T x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  rw [hT.re_inner_apply_eq_sum hN, ← (hT.eigenvectorBasis hN).repr.norm_map x,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

/-- Every ordered eigenvalue is attained on the unit sphere. -/
theorem exists_norm_eq_one_re_inner_apply_eq_eigenvalue {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) (i : Fin N) :
    ∃ x : E, ‖x‖ = 1 ∧ RCLike.re ⟪x, T x⟫_𝕜 = hT.eigenvalues hN i := by
  have h := (hT.eigenvectorBasis hN).orthonormal.1 i
  refine ⟨_, h, ?_⟩
  rw [hT.apply_eigenvectorBasis hN, inner_smul_right, inner_self_eq_norm_sq_to_K, h]
  simp

/-- A symmetric operator has numerical lower bound `c` precisely when every
ordered eigenvalue is at least `c`. -/
theorem le_rayleighInf_iff [Nontrivial E] {T : E →L[𝕜] E} (hT : T.toLinearMap.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) {c : ℝ} :
    c ≤ T.rayleighInf ↔ ∀ i, c ≤ hT.eigenvalues hN i := by
  rw [ContinuousLinearMap.le_rayleighInf_iff]
  constructor
  · intro h i
    obtain ⟨x, hx, he⟩ := hT.exists_norm_eq_one_re_inner_apply_eq_eigenvalue hN i
    specialize h x
    rw [hx, one_pow, mul_one, ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm] at h
    exact h.trans_eq he
  · intro h x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    exact hT.mul_norm_sq_le_re_inner_apply hN h x

theorem rayleighInf_eq_last {T : E →L[𝕜] E} (hT : T.toLinearMap.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N + 1) :
    T.rayleighInf = hT.eigenvalues hN (Fin.last N) := by
  let : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank 𝕜 E)
  exact le_antisymm ((hT.le_rayleighInf_iff hN).mp le_rfl _)
    ((hT.le_rayleighInf_iff hN).mpr fun i => hT.eigenvalues_antitone hN (Fin.le_last i))

variable {T : E →L[𝕜] E}

theorem abs_eigenvalues_last_sub_le {n : ℕ} {S : E →L[𝕜] E}
    (hT : T.toLinearMap.IsSymmetric) (hS : S.toLinearMap.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n + 1) :
    |hT.eigenvalues hn (Fin.last n) - hS.eigenvalues hn (Fin.last n)| ≤ ‖T - S‖ := by
  rw [← hT.rayleighInf_eq_last hn, ← hS.rayleighInf_eq_last hn, ← Real.dist_eq, ← dist_eq_norm]
  exact ContinuousLinearMap.lipschitzWith_rayleighInf.dist_le_mul _ _ |>.trans_eq
    (by simp)

theorem finrank_mul_eigenvalues_last_le_re_trace {n : ℕ}
    (hT : T.toLinearMap.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    (Module.finrank 𝕜 E : ℝ) * hT.eigenvalues hn (Fin.last n) ≤
      RCLike.re (LinearMap.trace 𝕜 E T.toLinearMap) := by
  rw [← hT.rayleighInf_eq_last hn]
  exact T.finrank_mul_rayleighInf_le_re_trace

/-- Let `T` and `U` be symmetric operators on an `N`-dimensional real or complex inner-product
space. If the quadratic form of `T` is bounded by that of `U` on a submodule `S`
and `dim S + i ≥ N + j`, then the `i`-th decreasing eigenvalue of `T` is bounded
by the `j`-th decreasing eigenvalue of `U`. The indices start at zero. -/
theorem eigenvalues_le_of_re_inner_le_on_submodule
    {T U : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hU : U.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) (S : Submodule 𝕜 E) (i j : Fin N)
    (hdim : N + j.val ≤ Module.finrank 𝕜 S + i.val)
    (hform : ∀ x ∈ S, RCLike.re ⟪x, T x⟫_𝕜 ≤ RCLike.re ⟪x, U x⟫_𝕜) :
    hT.eigenvalues hN i ≤ hU.eigenvalues hN j := by
  let bT := hT.eigenvectorBasis hN
  let bU := hU.eigenvectorBasis hN
  let P := Submodule.span 𝕜 (Set.range fun k : Finset.Iic i => bT k)
  let Q := Submodule.span 𝕜 (Set.range fun k : Finset.Ici j => bU k)
  have hP : Module.finrank 𝕜 P = i.val + 1 := by
    rw [show Module.finrank 𝕜 P = Fintype.card (Finset.Iic i) from
      finrank_span_eq_card (bT.toBasis.linearIndependent.comp _ Subtype.val_injective)]
    rw [Fintype.card_coe, Fin.card_Iic]
  have hQ : Module.finrank 𝕜 Q = N - j.val := by
    rw [show Module.finrank 𝕜 Q = Fintype.card (Finset.Ici j) from
      finrank_span_eq_card (bU.toBasis.linearIndependent.comp _ Subtype.val_injective)]
    rw [Fintype.card_coe, Fin.card_Ici]
  -- Intersect the spectral prefix and suffix with the comparison submodule.
  have hPQ := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hPQS := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ Q) S
  have hPQsup := (P ⊔ Q).finrank_le
  have hPQSsup := ((P ⊓ Q) ⊔ S).finrank_le
  rw [hN] at hPQsup hPQSsup
  have hj := j.isLt
  have hne : (P ⊓ Q) ⊓ S ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hPQS
    omega
  obtain ⟨x, ⟨⟨hxP, hxQ⟩, hxS⟩, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hLower : hT.eigenvalues hN i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜 := by
    rw [hT.re_inner_apply_eq_sum hN, ← bT.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← bT.repr_apply_apply]
    by_cases hk : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hN hk) (sq_nonneg _)
    · have hz := repr_eq_zero_of_mem_span bT (Finset.Iic i) hxP (by simpa using hk)
      dsimp only [bT] at hz ⊢
      simp [hz]
  have hUpper : RCLike.re ⟪x, U x⟫_𝕜 ≤ hU.eigenvalues hN j * ‖x‖ ^ 2 := by
    rw [hU.re_inner_apply_eq_sum hN, ← bU.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← bU.repr_apply_apply]
    by_cases hk : j ≤ k
    · exact mul_le_mul_of_nonneg_right (hU.eigenvalues_antitone hN hk) (sq_nonneg _)
    · have hz := repr_eq_zero_of_mem_span bU (Finset.Ici j) hxQ (by simpa using hk)
      dsimp only [bU] at hz ⊢
      simp [hz]
  exact le_of_mul_le_mul_right (hLower.trans ((hform x hxS).trans hUpper))
    (sq_pos_of_pos (norm_pos_iff.mpr hx))

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Let `T` and `U` be symmetric operators on an `N`-dimensional real or complex inner-product
space. If the quadratic form of `T` is bounded by that of `U` on a submodule `S`
and `dim S + i ≥ N + j`, then the `i`-th decreasing eigenvalue of `T` is bounded
by the `j`-th decreasing eigenvalue of `U`. The indices start at zero. -/
theorem eigenvalues_le_of_quadraticForm_le_on_submodule
    {T U : F →ₗ[ℝ] F} (hT : T.IsSymmetric) (hU : U.IsSymmetric)
    (hN : Module.finrank ℝ F = N) (S : Submodule ℝ F) (i j : Fin N)
    (hdim : N + j.val ≤ Module.finrank ℝ S + i.val)
    (hform : ∀ x ∈ S, ⟪x, T x⟫_ℝ ≤ ⟪x, U x⟫_ℝ) :
    hT.eigenvalues hN i ≤ hU.eigenvalues hN j := by
  exact hT.eigenvalues_le_of_re_inner_le_on_submodule hU hN S i j hdim hform

end Real

open scoped ComplexOrder

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] {A : V →ₗ[𝕜] V}

theorem card_filter_eigenvalues_ne_zero
    (hA : A.IsSymmetric) {n : ℕ} (hdim : Module.finrank 𝕜 V = n) :
    Finset.card {i : Fin n | hA.eigenvalues hdim i ≠ 0} = Module.finrank 𝕜 A.range := by
  classical
  have hcount := hA.card_filter_eigenvalues_eq hdim 0
  rw [Module.End.eigenspace_zero] at hcount
  simp only [RCLike.ofReal_eq_zero] at hcount
  have htotal := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i : Fin n => hA.eigenvalues hdim i = 0)
  rw [Finset.card_univ, Fintype.card_fin, hcount] at htotal
  change Module.finrank 𝕜 A.ker + Finset.card {i : Fin n | hA.eigenvalues hdim i ≠ 0} = n at htotal
  have hrank := A.finrank_range_add_finrank_ker
  rw [hdim] at hrank
  omega

theorem eigenvalues_eq_zero_of_finrank_range_eq_zero
    (hA : A.IsSymmetric) {n : ℕ} (hdim : Module.finrank 𝕜 V = n)
    (hrank : Module.finrank 𝕜 A.range = 0) (i : Fin n) :
    hA.eigenvalues hdim i = 0 := by
  by_contra h
  have hc := hA.card_filter_eigenvalues_ne_zero hdim
  rw [hrank, Finset.card_eq_zero] at hc
  have hi : i ∈ Finset.univ.filter (fun j => hA.eigenvalues hdim j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
  exact Finset.notMem_empty i (hc ▸ hi)

end LinearMap.IsSymmetric

namespace LinearMap.IsPositive

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] {A : V →ₗ[𝕜] V}


/-- In decreasing order the positive eigenvalues of a positive endomorphism
occupy exactly the first rank-many positions. -/
theorem eigenvalues_pos_iff_lt_finrank_range
    (hA : A.IsPositive) {n : ℕ} (hdim : Module.finrank 𝕜 V = n) (i : Fin n) :
    0 < hA.isSymmetric.eigenvalues hdim i ↔ i.val < Module.finrank 𝕜 A.range := by
  classical
  rw [← hA.isSymmetric.card_filter_eigenvalues_ne_zero hdim]
  have hmono := hA.isSymmetric.eigenvalues_antitone hdim
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆
        Finset.univ.filter (fun j => hA.isSymmetric.eigenvalues hdim j ≠ 0) :=
      fun j hj => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hi.trans_le (hmono (Finset.mem_Iic.mp hj))).ne'⟩
    simpa only [Fin.card_Iic, Nat.succ_le_iff] using Finset.card_le_card hsub
  · intro hi
    by_contra! hn
    have hsub : Finset.univ.filter (fun j => hA.isSymmetric.eigenvalues hdim j ≠ 0) ⊆
        Finset.Iio i := by
      intro j hj
      refine Finset.mem_Iio.mpr (lt_of_not_ge fun h => ?_)
      exact (Finset.mem_filter.mp hj).2 (le_antisymm ((hmono h).trans hn)
        (hA.nonneg_eigenvalues hdim j))
    exact hi.not_ge (by simpa only [Fin.card_Iio] using Finset.card_le_card hsub)

theorem eigenvalues_of_finrank_range_eq_one
    (hA : A.IsPositive) {n : ℕ} [NeZero n] (hdim : Module.finrank 𝕜 V = n)
    (hrank : Module.finrank 𝕜 A.range = 1) :
    0 < hA.isSymmetric.eigenvalues hdim 0 ∧
      ∀ i : Fin n, i ≠ 0 → hA.isSymmetric.eigenvalues hdim i = 0 := by
  have h (i : Fin n) := hA.eigenvalues_pos_iff_lt_finrank_range hdim i
  simp only [hrank, Nat.lt_one_iff] at h
  refine ⟨(h 0).2 rfl, fun i hi => le_antisymm (le_of_not_gt ?_)
    (hA.nonneg_eigenvalues hdim i)⟩
  exact fun hp => hi (Fin.ext ((h i).mp hp))

theorem eigenvalues_pos_of_finrank_range_eq
    (hA : A.IsPositive) {n : ℕ} (hdim : Module.finrank 𝕜 V = n)
    (hrank : Module.finrank 𝕜 A.range = n) (i : Fin n) :
    0 < hA.isSymmetric.eigenvalues hdim i := by
  exact (hA.eigenvalues_pos_iff_lt_finrank_range hdim i).mpr (hrank.symm ▸ i.isLt)

end LinearMap.IsPositive
