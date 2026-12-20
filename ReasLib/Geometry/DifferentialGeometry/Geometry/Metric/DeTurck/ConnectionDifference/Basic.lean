/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.MathlibBridge
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace PDE
namespace DeTurck

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- The difference of the two Mathlib Levi-Civita connections, in metric order. -/
def connectionDifference (g g' : SmoothRiemannianMetric I M) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  CovariantDerivative.difference (mathlibLeviCivitaOf g) (mathlibLeviCivitaOf g')

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem connectionDifference_apply (g g' : SmoothRiemannianMetric I M)
    {σ : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    connectionDifference (I := I) g g' x (σ x) v =
      (LeviCivita (I := I) g).toFun σ x v - (LeviCivita (I := I) g').toFun σ x v := by
  have h := IsCovariantDerivativeOn.difference_apply
    (mathlibLeviCivitaOf g).isCovariantDerivativeOnUniv
    (mathlibLeviCivitaOf g').isCovariantDerivativeOnUniv
    (x := x) (mem_univ x) (σ := σ) hσ
  have hmetric (m : SmoothRiemannianMetric I M) :
      (LeviCivita (I := I) m).toFun σ x v = (mathlibLeviCivitaOf m).toFun σ x v :=
    LeviCivita_apply_eq_mathlib (I := I) m hσ v
  rw [hmetric g, hmetric g']
  simpa only [connectionDifference, CovariantDerivative.difference, sub_apply] using
    congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x => A v) h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
/-- Compatibility with pointwise estimates stated for ReasLib's original connections. -/
theorem connectionDifference_eq_difference_leviCivita (g g' : SmoothRiemannianMetric I M) :
    connectionDifference (I := I) g g' =
      CovariantDerivative.difference (LeviCivita (I := I) g) (LeviCivita (I := I) g') := by
  funext x
  ext w v
  rw [← tangentConstAt_self (I := I) x w]
  have hσ := mdifferentiableAt_tangentConstAt_self (I := I) x w
  rw [connectionDifference_apply (I := I) g g' hσ v]
  have h := IsCovariantDerivativeOn.difference_apply
    (LeviCivita (I := I) g).isCovariantDerivativeOnUniv
    (LeviCivita (I := I) g').isCovariantDerivativeOnUniv
    (x := x) (mem_univ x) (σ := tangentConstAt x w) hσ
  simpa only [CovariantDerivative.difference, sub_apply] using
    (congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x => A v) h).symm

/- A change of reference metric splits the difference additively. -/
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifference_cocycle (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (w v : TangentSpace I x) :
    connectionDifference (I := I) g₁ g₂ x w v =
      connectionDifference (I := I) g₁ g₀ x w v + connectionDifference (I := I) g₀ g₂ x w v := by
  classical
  obtain ⟨σ, hσx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x w
  have hσ : MDiffAt (T% fun y => σ y) x := σ.mdifferentiableAt
  have h12 := connectionDifference_apply (I := I) g₁ g₂ hσ v
  have h10 := connectionDifference_apply (I := I) g₁ g₀ hσ v
  have h02 := connectionDifference_apply (I := I) g₀ g₂ hσ v
  rw [hσx] at h12 h10 h02
  rw [h12, h10, h02]
  abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp]
theorem connectionDifference_self (g : SmoothRiemannianMetric I M) :
    connectionDifference (I := I) g g = 0 := by
  funext x
  ext u v
  have h := connectionDifference_cocycle g g g x u v
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifference_antisymm (g h : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    connectionDifference g h x u v = -connectionDifference h g x u v := by
  have hcycle := connectionDifference_cocycle h g g x u v
  rw [connectionDifference_self] at hcycle
  exact eq_neg_of_add_eq_zero_left hcycle.symm

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem leviCivita_section_contMDiff (g : SmoothRiemannianMetric I M)
    {σ : Π x : M, TangentSpace I x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% σ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M =>
        (⟨x, (LeviCivita (I := I) g).toFun σ x⟩ :
          TotalSpace (E →L[ℝ] E) (fun x : M =>
            TangentSpace I x →L[ℝ] TangentSpace I x))) := by
  have hσ' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) Set.univ := by
    have h_le : ((∞ : WithTop ℕ∞) + 1) ≤ ∞ := by rw [ENat.coe_top_add_one]
    exact (hσ.of_le h_le).contMDiffOn
  have h := LeviCivita_section_contMDiffOn_univ (I := I) g hσ'
  rw [← contMDiffOn_univ]
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_contMDiff (g g' : SmoothRiemannianMetric I M)
    {σ τ : Π x : M, TangentSpace I x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% σ))
    (hτ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% τ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) := by
  have hcovg := leviCivita_section_contMDiff (I := I) g hσ
  have hcovg' := leviCivita_section_contMDiff (I := I) g' hσ
  have hg : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x
          ((LeviCivita (I := I) g).toFun σ x (τ x)))) :=
    ContMDiff.clm_bundle_apply (b := id) hcovg hτ
  have hg' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x
          ((LeviCivita (I := I) g').toFun σ x (τ x)))) :=
    ContMDiff.clm_bundle_apply (b := id) hcovg' hτ
  have hdiff := hg.sub_section hg'
  refine hdiff.congr (fun x => ?_)
  have hσ_at : MDiffAt (T% σ) x := (hσ x).mdifferentiableAt (by simp)
  have hval := connectionDifference_apply (I := I) g g' hσ_at (τ x)
  change (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ : TotalSpace E (TangentSpace I)) =
      ⟨x, ((fun y => (LeviCivita (I := I) g).toFun σ y (τ y)) -
        (fun y => (LeviCivita (I := I) g').toFun σ y (τ y))) x⟩
  rw [Pi.sub_apply, hval]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_contMDiffOn (g g' : SmoothRiemannianMetric I M)
    {U : Set M} {σ τ : Π x : M, TangentSpace I x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% σ))
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% τ) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) U := by
  have hcovg := (leviCivita_section_contMDiff (I := I) g hσ).contMDiffOn (s := U)
  have hcovg' := (leviCivita_section_contMDiff (I := I) g' hσ).contMDiffOn (s := U)
  have hg : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x
          ((LeviCivita (I := I) g).toFun σ x (τ x)))) U :=
    ContMDiffOn.clm_bundle_apply (b := id) hcovg hτ
  have hg' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x
          ((LeviCivita (I := I) g').toFun σ x (τ x)))) U :=
    ContMDiffOn.clm_bundle_apply (b := id) hcovg' hτ
  have hdiff := hg.sub_section hg'
  refine hdiff.congr (fun x _hx => ?_)
  have hσ_at : MDiffAt (T% σ) x := (hσ x).mdifferentiableAt (by simp)
  have hval := connectionDifference_apply (I := I) g g' hσ_at (τ x)
  change (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ : TotalSpace E (TangentSpace I)) =
      ⟨x, ((fun y => (LeviCivita (I := I) g).toFun σ y (τ y)) -
        (fun y => (LeviCivita (I := I) g').toFun σ y (τ y))) x⟩
  rw [Pi.sub_apply, hval]

end DeTurck
end PDE
end DifferentialGeometry
