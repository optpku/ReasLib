/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace DifferentialGeometry.Tensor0SBundle

noncomputable section

structure MetricFiberData (V : Type*) [AddCommGroup V] [Module Real V]
    [FiniteDimensional Real V] where
  flat : V ≃ₗ[Real] Module.Dual Real V
  symm : forall v w : V, flat v w = flat w v
  nonneg : forall v : V, 0 <= flat v v

namespace MetricFiberData

variable {V : Type*} [AddCommGroup V] [Module Real V] [FiniteDimensional Real V]

omit [FiniteDimensional ℝ V] in
private theorem dual_finrank_eq :
    Module.finrank Real V = Module.finrank Real (Module.Dual Real V) :=
  Subspace.dual_finrank_eq.symm

def ofFlat
    (flat : V →ₗ[Real] Module.Dual Real V)
    (hinj : Function.Injective flat)
    (hsymm : forall v w : V, flat v w = flat w v)
    (hnonneg : forall v : V, 0 <= flat v v) :
    MetricFiberData V where
  flat := LinearMap.linearEquivOfInjective flat hinj dual_finrank_eq
  symm := hsymm
  nonneg := hnonneg

def ofBilinForm (B : LinearMap.BilinForm ℝ V) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) : MetricFiberData V :=
  ofFlat B
    (LinearMap.ker_eq_bot.mp
      (LinearMap.separatingLeft_iff_ker_eq_bot.mp
        (LinearMap.BilinForm.separatingLeft_of_anisotropic hpos.anisotropic)))
    hsymm.eq hpos.nonneg

def inner (D : MetricFiberData V) (v w : V) : Real :=
  D.flat v w

@[simp] theorem ofBilinForm_inner (B : LinearMap.BilinForm ℝ V) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (v w : V) :
    (ofBilinForm B hsymm hpos).inner v w = B v w := rfl

def sharp (D : MetricFiberData V) : Module.Dual Real V ≃ₗ[Real] V :=
  D.flat.symm

@[simp] theorem inner_apply (D : MetricFiberData V) (v w : V) :
    D.inner v w = D.flat v w := by
  rfl

theorem inner_comm (D : MetricFiberData V) (v w : V) :
    D.inner v w = D.inner w v := by
  exact D.symm v w

theorem inner_nonneg (D : MetricFiberData V) (v : V) :
    0 <= D.inner v v := by
  exact D.nonneg v

theorem inner_self_eq_zero_iff (D : MetricFiberData V) (v : V) :
    D.inner v v = 0 ↔ v = 0 := by
  let B : LinearMap.BilinForm ℝ V := D.flat.toLinearMap
  have h : B v v = 0 ↔ v ∈ B.ker :=
    B.apply_apply_same_eq_zero_iff D.nonneg ⟨D.symm⟩
  exact h.trans D.flat.map_eq_zero_iff

theorem inner_pos_of_ne_zero (D : MetricFiberData V) {v : V} (hv : v ≠ 0) :
    0 < D.inner v v := by
  exact lt_of_le_of_ne' (D.inner_nonneg v) (mt (D.inner_self_eq_zero_iff v).mp hv)


@[reducible] def toCore (D : MetricFiberData V) : InnerProductSpace.Core Real V where
  inner := fun v w => D.inner v w
  conj_inner_symm := by
    intro x y
    exact D.symm y x
  re_inner_nonneg := by
    intro x
    simpa using D.inner_nonneg x
  add_left := by
    intro x y z
    simp [MetricFiberData.inner, map_add]
  smul_left := by
    intro x y r
    simp [MetricFiberData.inner, smul_eq_mul]
  definite := by
    intro x hx
    exact (D.inner_self_eq_zero_iff x).1 (by simpa using hx)

theorem toCore_inner (D : MetricFiberData V) (v w : V) :
    letI : InnerProductSpace.Core Real V := D.toCore
    letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup
    letI : InnerProductSpace Real V :=
      @InnerProductSpace.ofCore Real V _ _ _ D.toCore.toCore
    Inner.inner Real v w = D.inner v w := by
  change D.toCore.inner v w = D.inner v w
  rfl

def orthogonal (D : MetricFiberData V) (W : Submodule Real V) : Submodule Real V :=
  LinearMap.BilinForm.orthogonal D.flat.toLinearMap W

@[simp] theorem mem_orthogonal
    (D : MetricFiberData V) (W : Submodule Real V) (v : V) :
    v ∈ D.orthogonal W ↔ ∀ w ∈ W, D.inner w v = 0 :=
  Iff.rfl

def IsSymmetric (D : MetricFiberData V) (A : V →ₗ[Real] V) : Prop :=
  ∀ v w, D.inner (A v) w = D.inner v (A w)


/-- For a nonnegative symmetric endomorphism a null vector for the form
is exactly a vector in the kernel. -/
theorem IsSymmetric.inner_apply_self_eq_zero_iff
    {D : MetricFiberData V} {A : V →ₗ[ℝ] V} (hA : D.IsSymmetric A)
    (hn : ∀ v, 0 ≤ D.inner (A v) v) (v : V) :
    D.inner (A v) v = 0 ↔ A v = 0 := by
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hp : A.IsPositive := ⟨hA, hn⟩
  exact hp.re_inner_map_self_eq_zero_iff

theorem IsSymmetric.finrank_range_lt_of_null
    {D : MetricFiberData V} {A : V →ₗ[ℝ] V} (hA : D.IsSymmetric A)
    (hn : ∀ v, 0 ≤ D.inner (A v) v) {v : V} (hv : v ≠ 0)
    (hz : D.inner (A v) v = 0) : Module.finrank ℝ A.range < Module.finrank ℝ V := by
  have hker : v ∈ A.ker := (hA.inner_apply_self_eq_zero_iff hn v).mp hz
  have hkerpos : 0 < Module.finrank ℝ A.ker := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hker⟩, ?_⟩
    simpa using hv
  have hsum := A.finrank_range_add_finrank_ker
  omega

theorem IsSymmetric.inner_pos_of_nonnegative_of_finrank_range_eq
    {D : MetricFiberData V} {A : V →ₗ[ℝ] V} (hA : D.IsSymmetric A)
    (hn : ∀ v, 0 ≤ D.inner (A v) v)
    (hr : Module.finrank ℝ A.range = Module.finrank ℝ V) {v : V} (hv : v ≠ 0) :
    0 < D.inner (A v) v :=
  lt_of_le_of_ne' (hn v) (fun hz => hr.not_lt (hA.finrank_range_lt_of_null hn hv hz))

theorem trace_pos_of_isSymmetric_of_nonneg_of_ne_zero
    (D : MetricFiberData V) (A : V →ₗ[Real] V)
    (hAsymm : D.IsSymmetric A)
    (hAnonneg : ∀ v : V, 0 ≤ D.inner (A v) v)
    (hAne : A ≠ 0) :
    0 < LinearMap.trace Real V A := by
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hApos : A.IsPositive := ⟨hAsymm, hAnonneg⟩
  let B : OrthonormalBasis (Fin (Module.finrank Real V)) Real V :=
    stdOrthonormalBasis Real V
  let mat : Matrix (Fin (Module.finrank Real V)) (Fin (Module.finrank Real V)) Real :=
    LinearMap.toMatrix B.toBasis B.toBasis A
  have hmat : mat.PosSemidef := by
    dsimp [mat]
    exact (LinearMap.posSemidef_toMatrix_iff B).mpr hApos
  have hmat_ne : mat ≠ 0 := by
    intro hzero
    apply hAne
    apply (LinearMap.toMatrix B.toBasis B.toBasis).injective
    simpa [mat] using hzero
  have htrace_nonneg : 0 ≤ mat.trace := hmat.trace_nonneg
  have htrace_ne : mat.trace ≠ 0 := by
    intro hzero
    exact hmat_ne (hmat.trace_eq_zero_iff.mp hzero)
  have htrace_pos : 0 < mat.trace := lt_of_le_of_ne' htrace_nonneg htrace_ne
  rw [LinearMap.trace_eq_matrix_trace Real B.toBasis A]
  exact htrace_pos

theorem IsSymmetric.range_eq_orthogonal_ker
    {D : MetricFiberData V} {A : V →ₗ[Real] V} (hA : D.IsSymmetric A) :
    A.range = D.orthogonal A.ker := by
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hs : A.IsSymmetric := hA
  have ho : D.orthogonal A.ker = A.kerᗮ := by
    rfl
  rw [ho, ← hs.orthogonal_range]
  exact A.range.orthogonal_orthogonal.symm

variable {W : Type*} [AddCommGroup W] [Module Real W] [FiniteDimensional Real W]

theorem map_orthogonal_of_inner_eq
    (DV : MetricFiberData V) (DW : MetricFiberData W)
    (e : V ≃ₗ[Real] W)
    (hinner : ∀ v w, DW.inner (e v) (e w) = DV.inner v w)
    (K : Submodule Real V) :
    Submodule.map e.toLinearMap (DV.orthogonal K) =
      DW.orthogonal (Submodule.map e.toLinearMap K) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_orthogonal]
    rintro _ ⟨u, hu, rfl⟩
    change DW.inner (e u) (e v) = 0
    rw [hinner]
    exact (mem_orthogonal DV K v).mp hv u hu
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    change e.symm w ∈ DV.orthogonal K
    rw [mem_orthogonal]
    intro u hu
    have hw' := (mem_orthogonal DW (Submodule.map e.toLinearMap K) w).mp hw
      (e u) ⟨u, hu, rfl⟩
    calc
      DV.inner u (e.symm w) = DW.inner (e u) (e (e.symm w)) :=
        (hinner u (e.symm w)).symm
      _ = DW.inner (e u) w := by rw [e.apply_symm_apply]
      _ = 0 := hw'

noncomputable def submoduleProjection
    (D : MetricFiberData V) (W : Submodule Real V) : V →ₗ[Real] W := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module Real V := inferInstance
  letI : InnerProductSpace.Core Real V := D.toCore
  letI : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real V _ addV modV D.toCore
  letI : AddCommGroup V := addV
  letI : Module Real V := modV
  letI : InnerProductSpace Real V :=
    @InnerProductSpace.ofCore Real V _ _ _ D.toCore.toCore
  exact W.orthogonalProjectionOnto.toLinearMap

theorem submoduleProjection_inner
    (D : MetricFiberData V) (W : Submodule Real V) (v : V) (w : W) :
    D.inner (submoduleProjection D W v : V) w = D.inner v w := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module Real V := inferInstance
  let : InnerProductSpace.Core Real V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module Real V := modV
  let : InnerProductSpace Real V :=
    @InnerProductSpace.ofCore Real V _ _ _ D.toCore.toCore
  change Inner.inner Real (W.orthogonalProjectionOnto v : V) w = Inner.inner Real v w
  exact W.inner_orthogonalProjectionOnto_eq_of_mem_right w v

@[simp]
theorem submoduleProjection_eq_self
    (D : MetricFiberData V) (W : Submodule Real V) (v : V) (hv : v ∈ W) :
    submoduleProjection D W v = ⟨v, hv⟩ := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module Real V := inferInstance
  let : InnerProductSpace.Core Real V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module Real V := modV
  let : InnerProductSpace Real V :=
    @InnerProductSpace.ofCore Real V _ _ _ D.toCore.toCore
  let w : W := ⟨v, hv⟩
  simpa [submoduleProjection, w] using W.orthogonalProjectionOnto_mem_subspace_eq_self w

theorem submoduleProjection_inner_self_le
    (D : MetricFiberData V) (W : Submodule Real V) (v : V) :
    D.inner (submoduleProjection D W v : V) (submoduleProjection D W v : V) ≤
      D.inner v v := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module Real V := inferInstance
  let : InnerProductSpace.Core Real V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module Real V := modV
  let : InnerProductSpace Real V :=
    @InnerProductSpace.ofCore Real V _ _ _ D.toCore.toCore
  change Inner.inner Real (W.orthogonalProjectionOnto v : V) (W.orthogonalProjectionOnto v : V) ≤
    Inner.inner Real v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hnorm : ‖(W.orthogonalProjectionOnto v : V)‖ ≤ ‖v‖ := by
    simpa using W.norm_orthogonalProjectionOnto_apply_le v
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm

theorem exists_metric_linearEquiv
    (DV : MetricFiberData V) (DW : MetricFiberData W)
    (hfin : Module.finrank ℝ V = Module.finrank ℝ W) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ v w, DW.inner (e v) (e w) = DV.inner v w := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module Real V := inferInstance
  let addW : AddCommGroup W := inferInstance
  let modW : Module Real W := inferInstance
  let : InnerProductSpace.Core Real V := DV.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real V _ addV modV DV.toCore
  let : AddCommGroup V := addV
  let : Module Real V := modV
  let : InnerProductSpace Real V :=
    @InnerProductSpace.ofCore Real V _ _ _ DV.toCore.toCore
  let : InnerProductSpace.Core Real W := DW.toCore
  let : NormedAddCommGroup W :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real W _ addW modW DW.toCore
  let : AddCommGroup W := addW
  let : Module Real W := modW
  let : InnerProductSpace Real W :=
    @InnerProductSpace.ofCore Real W _ _ _ DW.toCore.toCore
  let bV := stdOrthonormalBasis Real V
  let bW := stdOrthonormalBasis Real W
  let e : V ≃ₗᵢ[Real] W := bV.equiv bW (finCongr hfin)
  refine ⟨e.toLinearEquiv, ?_⟩
  intro v w
  change Inner.inner Real (e v) (e w) = Inner.inner Real v w
  exact e.inner_map_map v w

section MetricEquiv

variable {V' W' : Type*}
  [NormedAddCommGroup V'] [NormedSpace Real V'] [FiniteDimensional Real V']
  [NormedAddCommGroup W'] [NormedSpace Real W'] [FiniteDimensional Real W']

theorem exists_metric_cle
    (DV : MetricFiberData V') (DW : MetricFiberData W')
    (hfin : Module.finrank Real V' = Module.finrank Real W') :
    ∃ e : V' ≃L[Real] W',
      ∀ v w, DW.inner (e v) (e w) = DV.inner v w := by
  classical
  obtain ⟨e, he⟩ := exists_metric_linearEquiv DV DW hfin
  exact ⟨e.toContinuousLinearEquiv, he⟩

end MetricEquiv

def adjoint (DV : MetricFiberData V) (DW : MetricFiberData W)
    (A : V →ₗ[Real] W) : W →ₗ[Real] V :=
  DV.flat.symm.toLinearMap.comp
    (A.dualMap.comp DW.flat.toLinearMap)

theorem adjoint_inner
    (DV : MetricFiberData V) (DW : MetricFiberData W)
    (A : V →ₗ[Real] W) (y : W) (x : V) :
    DV.inner (adjoint DV DW A y) x = DW.inner y (A x) := by
  unfold inner adjoint
  change
    DV.flat (DV.flat.symm
        ((A.dualMap.comp DW.flat.toLinearMap) y)) x =
      DW.flat y (A x)
  rw [DV.flat.apply_symm_apply]
  rfl

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def ofInnerProductSpace : MetricFiberData F :=
  ofFlat
    { toFun := fun v => (innerSL ℝ v).toLinearMap
      map_add' := by
        intro v w
        ext z
        exact inner_add_left v w z
      map_smul' := by
        intro c v
        ext z
        exact real_inner_smul_left v z c }
    (by
      intro v w h
      apply ext_inner_right ℝ
      intro z
      exact congrArg (fun f : Module.Dual ℝ F => f z) h)
    (fun v w => (real_inner_comm v w).symm)
    (fun v => real_inner_self_nonneg)

@[simp] theorem ofInnerProductSpace_inner (v w : F) :
    (ofInnerProductSpace (F := F)).inner v w = Inner.inner ℝ v w := rfl

end InnerProductSpace

end MetricFiberData

end

end DifferentialGeometry.Tensor0SBundle
