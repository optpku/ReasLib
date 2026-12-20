/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs

noncomputable section

open Bundle Set Manifold DifferentialGeometry.Tensor0SBundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance instCompleteSpaceE_keystone : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

namespace Integral.L2

/-- Joint smoothness in the base point and the parameter. -/
abbrev JointlySmoothCcTensorFamily
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Set ℝ)
    (A : ℝ → SmoothCcTensor g r s) : Prop :=
  ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
    (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
    (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel r s ℝ E)
      (E := fun x : M => TensorRSSpace r s I x) p.1
      ((A p.2).toSection p.1))
    ((Set.univ : Set M) ×ˢ S)

namespace JointlySmoothCcTensorFamily

variable (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set ℝ}
  {A B : ℝ → SmoothCcTensor g r s}

theorem const (A : SmoothCcTensor g r s) :
    JointlySmoothCcTensorFamily g r s S (fun _ => A) :=
  A.toSection.contMDiff.comp_contMDiffOn contMDiffOn_fst

theorem add (hA : JointlySmoothCcTensorFamily g r s S A)
    (hB : JointlySmoothCcTensorFamily g r s S B) :
    JointlySmoothCcTensorFamily g r s S (fun t => A t + B t) :=
  ContMDiffOn.add_bundle (b := Prod.fst) hA hB

theorem sub (hA : JointlySmoothCcTensorFamily g r s S A)
    (hB : JointlySmoothCcTensorFamily g r s S B) :
    JointlySmoothCcTensorFamily g r s S (fun t => A t - B t) :=
  ContMDiffOn.sub_bundle (b := Prod.fst) hA hB

/-- Pull a family back along a smooth change of the real parameter. -/
theorem reparametrize {T : Set ℝ} {f : ℝ → ℝ}
    (hA : JointlySmoothCcTensorFamily g r s S A)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f T) (hm : MapsTo f T S) :
    JointlySmoothCcTensorFamily g r s T (fun t => A (f t)) :=
  ContMDiffOn.comp hA
    (contMDiffOn_fst.prodMk (hf.comp contMDiffOn_snd (fun _ hp => hp.2)))
    (fun _ hp => ⟨hp.1, hm hp.2⟩)

theorem smul_of_contMDiffOn {f : ℝ → ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f S)
    (hA : JointlySmoothCcTensorFamily g r s S A) :
    JointlySmoothCcTensorFamily g r s S (fun t => f t • A t) :=
  ContMDiffOn.smul_bundle (b := Prod.fst)
    (hf.comp contMDiffOn_snd (fun _ hp => hp.2)) hA

theorem smul (c : ℝ) (hA : JointlySmoothCcTensorFamily g r s S A) :
    JointlySmoothCcTensorFamily g r s S (fun t => c • A t) :=
  smul_of_contMDiffOn g (f := fun _ => c) contMDiffOn_const hA

theorem param_smul (hA : JointlySmoothCcTensorFamily g r s S A) :
    JointlySmoothCcTensorFamily g r s S (fun t => t • A t) :=
  smul_of_contMDiffOn g (f := id) contMDiffOn_id hA

end JointlySmoothCcTensorFamily

end Integral.L2

theorem jointContMDiff_toModel_continuous_slice
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : ℝ → SmoothCcTensor g₀ r s) (S : Set ℝ)
    (hjoint : JointlySmoothCcTensorFamily g₀ r s S Φ)
    (x : M) :
    ContinuousOn (fun t : ℝ =>
      Tensor0SBundle.TensorRSSpace.toModel ((Φ t).toSection x)) S := by
  have hmap : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (x, t)) :=
    (contMDiff_const).prodMk contMDiff_id
  have hmaps : Set.MapsTo (fun t : ℝ => (x, t)) S ((Set.univ : Set M) ×ˢ S) :=
    fun t ht => ⟨Set.mem_univ _, ht⟩
  have hslice : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel r s ℝ E)) ∞
      (fun t : ℝ => TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x ((Φ t).toSection x)) S :=
    hjoint.comp hmap.contMDiffOn hmaps
  have hcont_total : ContinuousOn (fun t : ℝ =>
      TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x ((Φ t).toSection x)) S :=
    hslice.continuousOn
  set e := trivializationAt (Tensor0SBundle.TensorRSModel r s ℝ E)
    (fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x with he
  have hxbase : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hcoord : ContinuousOn (fun t : ℝ =>
      (e (TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x ((Φ t).toSection x))).2) S :=
    continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp hcont_total
      (fun t _ => e.mem_source.mpr hxbase))
  have hfibre : ContinuousOn (fun t : ℝ => (Φ t).toSection x) S := by
    have hkey : ∀ t : ℝ, (Φ t).toSection x =
        (e.continuousLinearEquivAt ℝ x hxbase).symm
          ((e (TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
            (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x
            ((Φ t).toSection x))).2) := by
      intro t
      have hp := Trivialization.apply_eq_prod_continuousLinearEquivAt
        (R := ℝ) (e := e) (b := x) hxbase ((Φ t).toSection x)
      have hsnd := congrArg Prod.snd hp
      simp only at hsnd
      rw [hsnd, ContinuousLinearEquiv.symm_apply_apply]
    have hrhs : ContinuousOn (fun t : ℝ =>
        (e.continuousLinearEquivAt ℝ x hxbase).symm
          ((e (TotalSpace.mk' (Tensor0SBundle.TensorRSModel r s ℝ E)
            (E := fun z : M => Tensor0SBundle.TensorRSSpace r s I z) x
            ((Φ t).toSection x))).2)) S :=
      (e.continuousLinearEquivAt ℝ x hxbase).symm.continuous.comp_continuousOn hcoord
    exact hrhs.congr (fun t _ => hkey t)
  exact Tensor0SBundle.TensorRSSpace.toModel_continuous.comp_continuousOn hfibre

end DifferentialGeometry
