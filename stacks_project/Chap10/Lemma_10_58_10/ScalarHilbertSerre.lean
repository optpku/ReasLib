/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.Hilbert
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.Algebra.Module.Graded.Span.Finite

@[expose] public section

open Filter
open HomogeneousIdeal
open scoped BigOperators DirectSum

-- Local instance justification (search instability): Mathlib keeps these canonical MvPolynomial
-- grading instances localized to avoid global instance diamonds.
attribute [local instance] MvPolynomial.gradedAlgebra
-- Local instance justification (search instability): the canonical decomposition is enabled only
-- for this source-facing scalar-grading calculation.
attribute [local instance] MvPolynomial.decomposition
-- Local instance justification (search instability): the homogeneous scalar monoid is confined to
-- this calculation so unrelated graded actions do not compete during inference.
attribute [local instance] MvPolynomial.HomogeneousSubmodule.gradedMonoid

noncomputable section

universe u v

section

variable {k : Type u} [Field k] {d : ℕ}
variable {M : Type v} [AddCommGroup M] [Module k M]
variable [Module (MvPolynomial (Fin d) k) M]

-- Local declaration justification (source-local notation): the fixed polynomial ring and its
-- homogeneous family recur throughout this source-specific projection calculation.
local notation "S" => MvPolynomial (Fin d) k
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin d) k

/-- Helper for Chap10 Lemma 10 58 10: a homogeneous scalar term contributes its full scalar
action to the matching scalar graded component. -/
lemma scalar_directsum_component_of_homogeneous_scalar_smul_same
    (ℳ : ℤ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {η n : ℤ} {e : ℕ} {a_e : S} (ha_e : a_e ∈ 𝒜 e)
    {m_eta : M} (hm_eta : m_eta ∈ ℳ η)
    (hnd : (e : ℤ) + η = n) :
    ((DirectSum.decompose ℳ (a_e • m_eta) n : ℳ n) : M) = a_e • m_eta := by
  -- The graded action puts this term in exactly one degree, so the matching projection is itself.
  have hsmul : a_e • m_eta ∈ ℳ ((e : ℤ) + η) :=
    SetLike.GradedSMul.smul_mem ha_e hm_eta
  subst n
  simpa using (DirectSum.decompose_of_mem_same ℳ hsmul)

/-- Helper for Chap10 Lemma 10 58 10: a homogeneous scalar term contributes nothing to any
off-degree scalar graded component. -/
lemma scalar_directsum_component_of_homogeneous_scalar_smul_ne
    (ℳ : ℤ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {η n : ℤ} {e : ℕ} {a_e : S} (ha_e : a_e ∈ 𝒜 e)
    {m_eta : M} (hm_eta : m_eta ∈ ℳ η)
    (hnd : (e : ℤ) + η ≠ n) :
    ((DirectSum.decompose ℳ (a_e • m_eta) n : ℳ n) : M) = 0 := by
  -- The same one-degree support statement makes every different projection vanish.
  have hsmul : a_e • m_eta ∈ ℳ ((e : ℤ) + η) :=
    SetLike.GradedSMul.smul_mem ha_e hm_eta
  simpa using (DirectSum.decompose_of_mem_ne ℳ hsmul hnd)

/-- Helper for Chap10 Lemma 10 58 10: for a scalar homogeneous module generator, only the scalar
component in the matching degree contributes to a fixed scalar graded projection. -/
lemma scalar_decompose_smul_homogeneous_generator_eq
    (ℳ : ℤ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {η n : ℤ} {e : ℕ} {a : S} {m : M}
    (hm : m ∈ ℳ η) (hnd : (e : ℤ) + η = n) :
    ((DirectSum.decompose ℳ (a • m) n : ℳ n) : M) =
      (((DirectSum.decompose 𝒜 a e : 𝒜 e) : S) • m) := by
  classical
  let g : ℕ → M := fun i ↦
    ((DirectSum.decompose ℳ ((((DirectSum.decompose 𝒜 a) i : 𝒜 i) : S) • m) n :
      ℳ n) : M)
  have happly :
      ((((∑ i ∈ (DirectSum.decompose 𝒜 a).support,
          DirectSum.decompose ℳ ((((DirectSum.decompose 𝒜 a) i : 𝒜 i) : S) • m)) n :
          ℳ n) : M)) =
        ∑ i ∈ (DirectSum.decompose 𝒜 a).support, g i := by
    -- Evaluate the degree-`n` coordinate after pushing decomposition through the finite sum.
    simpa [g] using congrArg (fun z : ℳ n ↦ (z : M))
      (DFinsupp.finset_sum_apply
        ((DirectSum.decompose 𝒜 a).support)
        (fun i ↦ DirectSum.decompose ℳ ((((DirectSum.decompose 𝒜 a) i : 𝒜 i) : S) • m))
        n)
  have hsum :
      ∑ i ∈ (DirectSum.decompose 𝒜 a).support, g i = g e := by
    by_cases he : e ∈ (DirectSum.decompose 𝒜 a).support
    · rw [Finset.sum_eq_single_of_mem e he]
      intro i hi hie
      have hi_ne : (i : ℤ) + η ≠ n := by
        intro hi_eq
        have hcast : (i : ℤ) = e := by
          linarith [hi_eq, hnd]
        exact hie (Int.ofNat.inj hcast)
      simpa [g] using
        (scalar_directsum_component_of_homogeneous_scalar_smul_ne
          (ℳ := ℳ) (ha_e := (DirectSum.decompose 𝒜 a i).2)
          (hm_eta := hm) hi_ne)
    · have hsum_zero :
          ∑ i ∈ (DirectSum.decompose 𝒜 a).support, g i = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hi_ne : (i : ℤ) + η ≠ n := by
          intro hi_eq
          have hcast : (i : ℤ) = e := by
            linarith [hi_eq, hnd]
          exact he (Int.ofNat.inj hcast ▸ hi)
        simpa [g] using
          (scalar_directsum_component_of_homogeneous_scalar_smul_ne
            (ℳ := ℳ) (ha_e := (DirectSum.decompose 𝒜 a i).2)
            (hm_eta := hm) hi_ne)
      have hezero : DirectSum.decompose 𝒜 a e = 0 := by
        simpa [DFinsupp.mem_support_iff] using he
      have hg_zero : g e = 0 := by
        simp [g, hezero]
      rw [hsum_zero, hg_zero]
  have hdecomp :
      ((DirectSum.decompose ℳ (a • m) n : ℳ n) : M) =
        ∑ i ∈ (DirectSum.decompose 𝒜 a).support, g i := by
    -- Expand the scalar into homogeneous components before acting on the fixed homogeneous vector.
    have h :=
      congrArg (fun z : S ↦ ((DirectSum.decompose ℳ (z • m) n : ℳ n) : M))
        (DirectSum.sum_support_decompose 𝒜 a)
    simpa [g, Finset.sum_smul, DirectSum.decompose_sum, happly] using h.symm
  calc
    ((DirectSum.decompose ℳ (a • m) n : ℳ n) : M) =
        ∑ i ∈ (DirectSum.decompose 𝒜 a).support, g i := hdecomp
    _ = g e := hsum
    _ = (((DirectSum.decompose 𝒜 a e : 𝒜 e) : S) • m) := by
          change
            ((DirectSum.decompose ℳ ((((DirectSum.decompose 𝒜 a) e : 𝒜 e) : S) • m) n :
                ℳ n) : M) =
              (((DirectSum.decompose 𝒜 a e : 𝒜 e) : S) • m)
          exact
            scalar_directsum_component_of_homogeneous_scalar_smul_same
              (ℳ := ℳ) (ha_e := (DirectSum.decompose 𝒜 a e).2)
              (hm_eta := hm) hnd

variable [IsScalarTower k (MvPolynomial (Fin d) k) M]

/-- Helper for Chap10 Lemma 10 58 10: multiplication by a degree-one scalar as a `k`-linear map
between consecutive scalar graded pieces. -/
def scalarDegreeOneMulMap
    (ℳ : ℤ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ]
    {a : S} (ha : a ∈ 𝒜 1) (n : ℤ) :
    ℳ (n - 1) →ₗ[k] ℳ n where
  toFun x :=
    ⟨a • (x : M), by
      have hmem : a • (x : M) ∈ ℳ ((1 : ℕ) +ᵥ (n - 1)) :=
        SetLike.GradedSMul.smul_mem ha x.2
      have hindex : ((1 : ℕ) +ᵥ (n - 1) : ℤ) = n := by
        change ((1 : ℕ) : ℤ) + (n - 1) = n
        ring
      simpa [hindex] using hmem⟩
  map_add' := by
    intro x y
    ext
    simp [smul_add]
  map_smul' := by
    intro c x
    ext
    -- The scalar action is `k`-linear because the `S`-action extends the `k`-action.
    calc
      a • c • (x : M) = a • ((algebraMap k S c) • (x : M)) := by
        rw [algebraMap_smul S c (x : M)]
      _ = (a * algebraMap k S c) • (x : M) := by
        rw [smul_smul]
      _ = (algebraMap k S c * a) • (x : M) := by
        rw [mul_comm]
      _ = (algebraMap k S c) • (a • (x : M)) := by
        rw [smul_smul]
      _ = c • a • (x : M) := by
        rw [algebraMap_smul S c (a • (x : M))]

/-- Helper for Chap10 Lemma 10 58 10: rank-nullity for the degree-one multiplication map at the
scalar graded-piece surface. -/
lemma scalarDegreeOneMulMap_finrankExact
    (ℳ : ℤ → Submodule k M)
    [SetLike.GradedSMul 𝒜 ℳ]
    (hfinite : ∀ n, Module.Finite k (ℳ n))
    {a : S} (ha : a ∈ 𝒜 1) (n : ℤ) :
    Module.finrank k (LinearMap.range (scalarDegreeOneMulMap (ℳ := ℳ) ha n)) +
        Module.finrank k (LinearMap.ker (scalarDegreeOneMulMap (ℳ := ℳ) ha n)) =
      Module.finrank k (ℳ (n - 1)) := by
  let μ : ℳ (n - 1) →ₗ[k] ℳ n := scalarDegreeOneMulMap (ℳ := ℳ) ha n
  let _ : Module.Finite k (ℳ (n - 1)) := hfinite (n - 1)
  let _ : Module.Finite k (LinearMap.ker μ) := inferInstance
  -- Identify the quotient by the kernel with the range, then apply finite-dimensional rank-nullity.
  rw [← LinearEquiv.finrank_eq μ.quotKerEquivRange]
  exact (LinearMap.ker μ).finrank_quotient_add_finrank

end
