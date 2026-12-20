/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.Resolvent

/-! # Powers of the scalar Laplacian domain

The resolvent lands in the Sobolev completion. Its powers in the L²
endomorphism algebra describe all subsequent domain conditions.
-/

noncomputable section

open Manifold MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The common graph domain up to order `k`, in the H¹ completion. -/
def laplacianDomainPow (g : SmoothRiemannianMetric I M) : ℕ → Submodule ℝ (H1Compl g)
  | 0 => ⊤
  | k + 1 => LinearMap.range
      ((resolvent g).toLinearMap.comp (resolventL2 g ^ k).toLinearMap)

variable (g : SmoothRiemannianMetric I M)

@[simp] lemma laplacianDomainPow_zero : laplacianDomainPow g 0 = ⊤ := rfl

@[simp] lemma laplacianDomainPow_one : laplacianDomainPow g 1 = laplacianDomain g := by
  rw [laplacianDomainPow, pow_zero]
  rfl

lemma laplacianDomainPow_succ_mem_iff (k : ℕ) {u : H1Compl g} :
    u ∈ laplacianDomainPow g (k + 1) ↔
      ∃ f, u = resolvent g ((resolventL2 g ^ k) f) := by
  rw [laplacianDomainPow, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

theorem laplacianDomainPow_antitone : Antitone (laplacianDomainPow g) := by
  rintro (_ | j) k hj
  · exact le_top
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.succ_add]
  intro u hu
  obtain ⟨f, rfl⟩ := (laplacianDomainPow_succ_mem_iff g _).mp hu
  rw [pow_add]
  exact (laplacianDomainPow_succ_mem_iff g _).mpr ⟨(resolventL2 g ^ n) f, rfl⟩

lemma laplacianDomainPow_succ_subset_laplacianDomain (k : ℕ) :
    laplacianDomainPow g (k + 1) ≤ laplacianDomain g := by
  rw [← laplacianDomainPow_one]
  exact laplacianDomainPow_antitone g (Nat.succ_le_succ (Nat.zero_le k))

/-- The L² image of the positive-order domain is exactly the range of
the corresponding resolvent power. -/
theorem exists_laplacianDomainPow_lift_iff (k : ℕ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    (∃ v ∈ laplacianDomainPow g (k + 1), H1ComplToLp g v = u) ↔
      ∃ f, (resolventL2 g ^ (k + 1)) f = u := by
  rw [pow_succ']
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨f, rfl⟩ := (laplacianDomainPow_succ_mem_iff g k).mp hv
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, (laplacianDomainPow_succ_mem_iff g k).mpr ⟨f, rfl⟩, rfl⟩

/-- Removing one resolvent reduces the power by one. -/
theorem laplacianDomainPow_succ_preimage_iff (k : ℕ) {u : H1Compl g}
    (hu : u ∈ laplacianDomain g) :
    u ∈ laplacianDomainPow g (k + 1) ↔
      ∃ f, (resolventL2 g ^ k) f = laplacianDomain.preimage g ⟨u, hu⟩ := by
  rw [laplacianDomainPow_succ_mem_iff]
  refine exists_congr fun f => ?_
  rw [← (resolvent_injective g).eq_iff (a := (resolventL2 g ^ k) f),
    resolvent_laplacianDomain_preimage_eq, eq_comm]

theorem laplacianDomainPow_add_two_iff (k : ℕ) {u : H1Compl g}
    (hu : u ∈ laplacianDomain g) :
    u ∈ laplacianDomainPow g (k + 2) ↔
      ∃ v ∈ laplacianDomainPow g (k + 1),
        H1ComplToLp g v = laplacianDomain.preimage g ⟨u, hu⟩ :=
  (laplacianDomainPow_succ_preimage_iff g (k + 1) hu).trans
    (exists_laplacianDomainPow_lift_iff g k _).symm

/-- A smooth function is in every power domain. -/
theorem smoothToH1Compl_mem_laplacianDomainPow (k : ℕ) (v : SmoothScalar g) :
    smoothToH1Compl g v ∈ laplacianDomainPow g k := by
  induction k generalizing v with
  | zero => exact Submodule.mem_top
  | succ k ih =>
    cases k with
    | zero => simpa using smoothToH1Compl_mem_laplacianDomain v
    | succ k =>
      refine (laplacianDomainPow_add_two_iff g k
        (smoothToH1Compl_mem_laplacianDomain v)).mpr ⟨_, ih v.oneSubLapClassical, ?_⟩
      rw [H1ComplToLp_smoothToH1Compl, laplacianDomain_preimage_smoothToH1Compl]

theorem resolventL2_smoothToLp_oneSubLap (v : SmoothScalar g) :
    resolventL2 g (smoothToLp g v.oneSubLapClassical) = smoothToLp g v := by
  rw [resolventL2_apply, ← smoothToH1Compl_eq_resolvent_oneSubLap v,
    H1ComplToLp_smoothToH1Compl]

end DifferentialGeometry.Analysis.Laplacian

end
