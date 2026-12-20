/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InnerProductSpace.GramSchmidt
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Data.List.Induction
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum

/-!
# Paths of real linear maps of positive determinant

An orthogonal map of positive determinant can be deformed to the identity by
moving the normals of successive pairs of reflections. For a general map,
Gram–Schmidt gives a triangular factor with positive diagonal. Interpolating
this factor to the identity leaves an orthogonal map of positive determinant.
-/

public section

noncomputable section

open Set Module Submodule InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace LinearIsometryEquiv

theorem det_mul (A B : E ≃ₗᵢ[ℝ] E) :
    LinearMap.det (A * B).toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap :=
  map_mul LinearMap.det A.toLinearMap B.toLinearMap

variable [FiniteDimensional ℝ E]

private abbrev reflect (u : E) := (ℝ ∙ u)ᗮ.reflection

private theorem det_reflect {u : E} (hu : u ≠ 0) :
    LinearMap.det (reflect u).toLinearMap = -1 := by
  rw [reflect, Submodule.det_reflection, orthogonal_orthogonal, finrank_span_singleton hu, pow_one]

omit [FiniteDimensional ℝ E] in
private theorem continuous_reflect_path {u v : E} (γ : Path u v)
    (hγ : ∀ t, γ t ≠ 0) (x : E) : Continuous fun t => reflect (γ t) x := by
  have h (w : E) : reflect w x =
      -((2 : ℝ) • ((inner ℝ w x / ‖w‖ ^ 2) • w) - x) := by
    simpa only [two_smul, add_smul, RCLike.ofReal_real_eq_id, id_eq] using
      (Submodule.reflection_orthogonal_apply (ℝ ∙ w) x).trans
        (congrArg Neg.neg (Submodule.reflection_singleton_apply w x))
  simp_rw [h]
  exact ((((γ.continuous.inner continuous_const).div (γ.continuous.norm.pow 2)
    (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hγ t)))).smul γ.continuous).const_smul
    (2 : ℝ)).sub continuous_const |>.neg

private abbrev asCLM (U : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  U.toContinuousLinearEquiv.toContinuousLinearMap

private theorem joinedIn_reflections (l : List E) (hl : l.length ≤ finrank ℝ E)
    (hn : ∀ u ∈ l, u ≠ 0)
    (hd : 0 < LinearMap.det (l.map reflect).prod.toLinearMap) :
    JoinedIn {A : E →L[ℝ] E | 0 < A.det} (asCLM (l.map reflect).prod) 1 := by
  induction l using List.twoStepInduction with
  | nil => exact JoinedIn.refl hd
  | singleton u =>
    rw [List.map_singleton, List.prod_singleton, det_reflect (hn u (by simp))] at hd
    norm_num at hd
  | cons_cons u v l ih _ =>
    have hu := hn u (by simp)
    have hv := hn v (by simp)
    simp only [List.map_cons, List.prod_cons, det_mul, det_reflect hu, det_reflect hv,
      neg_one_mul, neg_neg] at hd
    have hr : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank
      (by simp only [List.length_cons] at hl; omega)
    have hp := (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : E)).joinedIn
      v (by simpa using hv) u (by simpa using hu)
    let γ := hp.somePath
    have hγ : ∀ t, γ t ≠ 0 := fun t => hp.somePath_mem t
    let Q := (l.map reflect).prod
    refine JoinedIn.trans ?_ (ih (by simp only [List.length_cons] at hl; omega)
      (fun w hw => hn w (by simp [hw])) hd)
    let p (t : unitInterval) := asCLM (reflect u * (reflect (γ t) * Q))
    have hc : Continuous p := by
      refine continuous_clm_apply.mpr fun x => ?_
      exact (reflect u).continuous.comp (continuous_reflect_path γ hγ (Q x))
    have hs : p 0 = asCLM ((List.map reflect (u :: v :: l)).prod) := by
      simp only [p, γ.source, List.map_cons, List.prod_cons, Q]
    have ht : p 1 = asCLM Q := by
      simp only [p, γ.target, ← mul_assoc, reflect, reflection_mul_reflection, one_mul]
    refine ⟨⟨⟨p, hc⟩, hs, ht⟩, fun t => ?_⟩
    change 0 < LinearMap.det (reflect u * (reflect (γ t) * Q)).toLinearMap
    rwa [det_mul, det_mul, det_reflect hu, det_reflect (hγ t), neg_one_mul, neg_one_mul, neg_neg]

/-- The path removes two reflections at each step. The length bound supplies
a second dimension exactly when there are two reflections left to pair. -/
theorem joinedIn_det_pos_one (U : E ≃ₗᵢ[ℝ] E) (hd : 0 < LinearMap.det U.toLinearMap) :
    JoinedIn {A : E →L[ℝ] E | 0 < A.det} U.toContinuousLinearEquiv.toContinuousLinearMap 1 := by
  classical
  obtain ⟨l, hl, hU⟩ := U.reflections_generate_dim
  have hz : reflect (0 : E) = 1 := by
    ext x
    exact reflection_mem_subspace_eq_self (by simp)
  have he : ∀ k : List E, ((k.filter fun x => decide (x ≠ 0)).map reflect).prod =
      (k.map reflect).prod := by
    intro k
    induction k with
    | nil => rfl
    | cons v k ih =>
      by_cases hv : v = 0
      · subst v
        rw [List.filter_cons_of_neg (by simp)]
        simp only [List.map_cons, List.prod_cons, hz, one_mul, ih]
      · rw [List.filter_cons_of_pos (by simpa using hv)]
        simp only [List.map_cons, List.prod_cons, ih]
  have hu : U = ((l.filter fun x => decide (x ≠ 0)).map reflect).prod :=
    hU.trans (he l).symm
  rw [hu] at hd ⊢
  exact joinedIn_reflections _ ((List.length_filter_le _ _).trans hl)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2) hd

end LinearIsometryEquiv

/-- Interpolation to the identity preserves the sign of a triangular matrix
with positive diagonal. -/
theorem Matrix.IsUpperTriangular.det_interpolation_pos {ι : Type*} [Fintype ι]
    [LinearOrder ι] {R : Matrix ι ι ℝ} (hR : R.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i)
    (t : unitInterval) :
    0 < ((1 - (t : ℝ)) • R + (t : ℝ) • (1 : Matrix ι ι ℝ)).det := by
  have htri : ((1 - (t : ℝ)) • R + (t : ℝ) • (1 : Matrix ι ι ℝ)).IsUpperTriangular := by
    intro i j hij
    simp [Matrix.one_apply_ne (show i ≠ j from ne_of_gt hij), hR hij]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_pos fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rcases t.property.2.eq_or_lt with ht | ht
  · simp [ht]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) (hdiag i)) t.property.1

namespace ContinuousLinearMap

private theorem det_mul_interpolation_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b g : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (htri : (LinearMap.toMatrix b.toBasis g.toBasis A.toLinearMap).IsUpperTriangular)
    (hdiag : ∀ i, 0 < LinearMap.toMatrix b.toBasis g.toBasis A.toLinearMap i i) :
    ∀ t : unitInterval,
      0 < LinearMap.det (b.equiv g (Equiv.refl ι)).symm.toLinearMap *
        ((1 - (t : ℝ)) • A + (t : ℝ) •
          (b.equiv g (Equiv.refl ι)).toContinuousLinearEquiv.toContinuousLinearMap).det := by
  let Q := b.equiv g (Equiv.refl ι)
  let p (t : unitInterval) : E →L[ℝ] E :=
    (1 - (t : ℝ)) • A + (t : ℝ) • Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hd (t : unitInterval) : 0 < LinearMap.det Q.symm.toLinearMap * (p t).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp, ← LinearMap.det_toMatrix b.toBasis]
    have he : LinearMap.toMatrix b.toBasis b.toBasis
          (Q.symm.toLinearMap.comp (p t).toLinearMap) =
        (1 - (t : ℝ)) • LinearMap.toMatrix b.toBasis g.toBasis A.toLinearMap +
          (t : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      change inner ℝ (b i) (Q.symm (p t (b j))) = _
      rw [← Q.inner_map_map, Q.apply_symm_apply]
      simp [p, Q, LinearMap.toMatrix_apply, g.coe_toBasis_repr_apply, g.repr_apply_apply,
        inner_add_right, real_inner_smul_right, orthonormal_iff_ite.mp g.orthonormal,
        Matrix.one_apply]
    rw [he]
    exact htri.det_interpolation_pos hdiag t
  exact hd

variable [FiniteDimensional ℝ E]

section Reduction

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (A : E →L[ℝ] E) (b : OrthonormalBasis ι ℝ E)

/-- The orthogonal factor in the QR decomposition, using the order of the given basis. -/
@[expose] def orthogonalFactor : E ≃ₗᵢ[ℝ] E :=
  b.equiv (gramSchmidtOrthonormalBasis (finrank_eq_card_basis b.toBasis)
    (fun i => A (b i))) (Equiv.refl _)

/-- Deform the triangular factor to the identity along a straight line. -/
@[expose] def orthogonalFactorPath :
    Path A (A.orthogonalFactor b).toContinuousLinearEquiv.toContinuousLinearMap where
  toFun t := (1 - (t : ℝ)) • A +
    (t : ℝ) • (A.orthogonalFactor b).toContinuousLinearEquiv.toContinuousLinearMap
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem det_mul_orthogonalFactorPath_pos (ha : A.det ≠ 0) (t : unitInterval) :
    0 < LinearMap.det (A.orthogonalFactor b).symm.toLinearMap *
      (A.orthogonalFactorPath b t).det := by
  let f := fun i => A (b i)
  have hi : LinearIndependent ℝ f :=
    b.toBasis.linearIndependent.map' A.toLinearMap
      (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ha))
  let hd := Module.finrank_eq_card_basis b.toBasis
  let g := gramSchmidtOrthonormalBasis hd f
  have hc : LinearMap.toMatrix b.toBasis g.toBasis A.toLinearMap = g.toBasis.toMatrix f := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, f]
  have ht : (LinearMap.toMatrix b.toBasis g.toBasis A.toLinearMap).IsUpperTriangular := by
    rw [hc]
    exact gramSchmidtOrthonormalBasis_inv_isUpperTriangular hd f
  have hp : ∀ i, 0 < LinearMap.toMatrix b.toBasis g.toBasis A.toLinearMap i i := by
    intro i
    rw [hc, Module.Basis.toMatrix_apply, g.coe_toBasis_repr_apply, g.repr_apply_apply,
      gramSchmidtOrthonormalBasis_inner_eq_norm hd hi, RCLike.ofReal_real_eq_id, id_eq]
    exact norm_pos_iff.mpr (gramSchmidt_ne_zero i hi)
  exact det_mul_interpolation_pos b g A ht hp t

theorem det_orthogonalFactorPath_ne_zero (ha : A.det ≠ 0) (t : unitInterval) :
    (A.orthogonalFactorPath b t).det ≠ 0 :=
  right_ne_zero_of_mul (A.det_mul_orthogonalFactorPath_pos b ha t).ne'

theorem sign_det_orthogonalFactorPath (ha : A.det ≠ 0) (t : unitInterval) :
    SignType.sign (A.orthogonalFactorPath b t).det = SignType.sign A.det := by
  let Q := A.orthogonalFactor b
  have h (s : unitInterval) :
      SignType.sign (A.orthogonalFactorPath b s).det = SignType.sign (LinearMap.det Q.toLinearMap) := by
    have he : (A.orthogonalFactorPath b s).det = LinearMap.det Q.toLinearMap *
        (LinearMap.det Q.symm.toLinearMap * (A.orthogonalFactorPath b s).det) := by
      rw [← mul_assoc, ← LinearIsometryEquiv.det_mul, show Q * Q.symm = 1 from mul_inv_cancel Q]
      change _ = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) * _
      rw [LinearMap.det_id, one_mul]
    rw [he, sign_mul, sign_pos (A.det_mul_orthogonalFactorPath_pos b ha s), mul_one]
  exact (h t).trans (by simpa only [Path.source] using (h 0).symm)

end Reduction

/-- Every orientation-preserving endomorphism of a finite-dimensional real
inner product space can be joined to the identity through such maps. -/
theorem joinedIn_det_pos_one (A : E →L[ℝ] E) (ha : 0 < A.det) :
    JoinedIn {B : E →L[ℝ] E | 0 < B.det} A 1 := by
  let b := stdOrthonormalBasis ℝ E
  have hd := A.det_mul_orthogonalFactorPath_pos b ha.ne'
  have hq := pos_of_mul_pos_left (show 0 < LinearMap.det (A.orthogonalFactor b).symm.toLinearMap *
      A.det by simpa only [Path.source] using hd 0) ha.le
  have h : JoinedIn {B : E →L[ℝ] E | 0 < B.det} A
      (A.orthogonalFactor b).toContinuousLinearEquiv.toContinuousLinearMap :=
    ⟨A.orthogonalFactorPath b, fun t => pos_of_mul_pos_right (hd t) hq.le⟩
  exact h.trans ((A.orthogonalFactor b).joinedIn_det_pos_one h.target_mem)

theorem joinedIn_det_pos {A B : E →L[ℝ] E} (ha : 0 < A.det) (hb : 0 < B.det) :
    JoinedIn {L : E →L[ℝ] E | 0 < L.det} A B :=
  (A.joinedIn_det_pos_one ha).trans (B.joinedIn_det_pos_one hb).symm

theorem isPathConnected_det_pos :
    IsPathConnected {A : E →L[ℝ] E | 0 < A.det} := by
  have he : 0 < (1 : E →L[ℝ] E).det := by
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact one_pos
  exact ⟨1, he, fun B hb => (B.joinedIn_det_pos_one hb).symm⟩

end ContinuousLinearMap

/-- A path of injective linear maps gives a homotopy that avoids zero off
the origin and has a uniform operator norm bound. -/
theorem JoinedIn.exists_bounded_linear_homotopy
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B : X →L[ℝ] Y} (h : JoinedIn {L : X →L[ℝ] Y | Function.Injective L} A B) :
    ∃ H : (⟨A, A.continuous⟩ : C(X, Y)).Homotopy ⟨B, B.continuous⟩,
      (∀ t z, z ≠ 0 → H (t, z) ≠ 0) ∧ ∃ C : ℝ, ∀ t z, ‖H (t, z)‖ ≤ C * ‖z‖ := by
  obtain ⟨γ, hγ⟩ := h
  let H : (⟨A, A.continuous⟩ : C(X, Y)).Homotopy ⟨B, B.continuous⟩ :=
    { toFun := fun p => γ p.1 p.2
      continuous_toFun := (γ.continuous.comp continuous_fst).clm_apply continuous_snd
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn γ.continuous.continuousOn
  refine ⟨H, fun t z hz => ?_, C, fun t z => ?_⟩
  · exact fun he => hz ((show Function.Injective (γ t) from hγ t)
      (he.trans (map_zero (γ t)).symm))
  exact ((γ t).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hC t (mem_univ t)) (norm_nonneg _))

theorem ContinuousLinearMap.exists_homotopy_of_det_pos [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (ha : 0 < A.det) :
    ∃ H : (⟨A, A.continuous⟩ : C(E, E)).Homotopy (ContinuousMap.id E),
      (∀ t z, z ≠ 0 → H (t, z) ≠ 0) ∧ ∃ C : ℝ, ∀ t z, ‖H (t, z)‖ ≤ C * ‖z‖ := by
  have h : {B : E →L[ℝ] E | 0 < B.det} ⊆ {B | Function.Injective B} := by
    intro B hb
    exact LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt
      (LinearMap.det_eq_zero_iff_ker_ne_bot (f := B.toLinearMap)).mpr
      (show 0 < B.det from hb).ne'))
  exact ((A.joinedIn_det_pos_one ha).mono h).exists_bounded_linear_homotopy
