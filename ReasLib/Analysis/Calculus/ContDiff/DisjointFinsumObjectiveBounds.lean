/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumExtension
public import ReasLib.Analysis.Calculus.ContDiff.DisjointFinsumHessianBound
public import ReasLib.Analysis.Convex.HessianPerturbation.Bounds

/-!
# Hessian and strong convexity bounds for disjoint perturbations

The objective is half the squared distance to a fixed point plus a sum of
perturbations supported in pairwise disjoint shrinking balls. Boundary decay
of the sum and its first two derivatives makes its zero extension across the
closed set of interest twice continuously differentiable. A bound η on the second
derivative norm of each summand on its support gives global Hessian bounds
1 − η and 1 + η. When η < 1, the objective is strongly convex with modulus 1 − η.
-/

public section

open Filter Set Topology

universe u

namespace DisjointFinsum

variable {E : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Adding the zero extension of a disjoint shrinking finsum to half the squared distance
from `C` gives global Hessian bounds `1 - eta` and `1 + eta`. The closed set `Gamma`
contains the cluster points of the ball centers. Off `Gamma`, the value and first derivative
of the finsum, divided by squared distance and distance to `Gamma` respectively, tend to
zero as that distance tends to zero, and the second derivative tends to zero without scaling.
Each twice continuously differentiable summand has second derivative norm at most `eta`
on its topological support. -/
theorem hasHessianBounds_halfNormSq_add_zeroExtendedFinsum
    (C : E) (Gamma : Set E) (x : ℕ → E) (rho : ℕ → ℝ) (psi : ℕ → E → ℝ)
    (eta : ℝ) (heta : 0 ≤ eta) (hGamma : IsClosed Gamma)
    (hcluster : ∀ y, MapClusterPt y atTop x → y ∈ Gamma)
    (hrho : ∀ k, 0 ≤ rho k) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hballs : Set.univ.PairwiseDisjoint (fun k ↦ Metric.closedBall (x k) (rho k)))
    (hsupport : ∀ k, tsupport (psi k) ⊆ Metric.closedBall (x k) (rho k))
    (hsmooth : ∀ k, ContDiff ℝ 2 (psi k))
    (hbound : ∀ k z, z ∈ tsupport (psi k) →
      ‖fderiv ℝ (fderiv ℝ (psi k)) z‖ ≤ eta)
    (hvalue : Tendsto (fun z ↦ ‖∑ᶠ k, psi k z‖ / Metric.infDist z Gamma ^ 2)
      (comap (fun z ↦ Metric.infDist z Gamma) (𝓝 0) ⊓ principal Gammaᶜ) (𝓝 0))
    (hderiv : Tendsto (fun z ↦ ‖fderiv ℝ (fun w ↦ ∑ᶠ k, psi k w) z‖ /
        Metric.infDist z Gamma)
      (comap (fun z ↦ Metric.infDist z Gamma) (𝓝 0) ⊓ principal Gammaᶜ) (𝓝 0))
    (hsecond : Tendsto
      (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fun w ↦ ∑ᶠ k, psi k w)) z‖)
      (comap (fun z ↦ Metric.infDist z Gamma) (𝓝 0) ⊓ principal Gammaᶜ) (𝓝 0)) :
    HasHessianBounds (1 - eta) (1 + eta)
      (fun y ↦ (1 / 2 : ℝ) * ‖y - C‖ ^ 2 +
        Gammaᶜ.indicator (fun w ↦ ∑ᶠ k, psi k w) y) := by
  have hPsi : ContDiff ℝ 2
      (Gammaᶜ.indicator (fun w ↦ ∑ᶠ k, psi k w)) :=
    _root_.contDiff_two_indicator_compl_finsum_of_decay Gamma x rho psi hGamma hcluster hrho hrho0
      hballs hsupport hsmooth hvalue hderiv hsecond
  apply HessianPerturbation.hasHessianBounds_halfNormSq_sub_add_of_secondFDeriv_norm_le
    C (Gammaᶜ.indicator (fun w ↦ ∑ᶠ k, psi k w)) eta hPsi
  intro y
  exact _root_.norm_secondFDeriv_indicator_compl_finsum_le_of_tsupport_bound
    Gamma x rho psi eta heta hGamma hcluster hrho hrho0 hballs hsupport hsmooth hbound
      hvalue hderiv y

/-- Adding the zero extension of a finsum supported in pairwise disjoint shrinking balls to
half the squared distance from `C` gives global strong convexity with modulus `1 - η`.
The closed set `Γset` contains the cluster points of the ball centers. As the distance
to `Γset` tends to zero off that set, the value and first derivative norms divided by
squared distance and distance respectively, and the unscaled second derivative norm,
tend to zero, giving a `C²` zero extension. Each `C²` summand has second Fréchet
derivative norm at most `η` on its topological support, where `0 ≤ η < 1`. -/
theorem strongConvexOn_halfNormSq_add_zeroExtendedFinsum
    (C : E) (Γset : Set E) (x : ℕ → E) (ρ : ℕ → ℝ) (ψ : ℕ → E → ℝ)
    (η : ℝ) (hη : η < 1) (hη_nonneg : 0 ≤ η)
    (hΓ : IsClosed Γset)
    (hcluster : ∀ y, MapClusterPt y atTop x → y ∈ Γset)
    (hρ : ∀ k, 0 ≤ ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0))
    (hballs : Set.univ.PairwiseDisjoint (fun k ↦ Metric.closedBall (x k) (ρ k)))
    (hsupport : ∀ k, tsupport (ψ k) ⊆ Metric.closedBall (x k) (ρ k))
    (hsmooth : ∀ k, ContDiff ℝ 2 (ψ k))
    (hbound : ∀ k z, z ∈ tsupport (ψ k) →
      ‖fderiv ℝ (fderiv ℝ (ψ k)) z‖ ≤ η)
    (hvalue : Tendsto (fun z ↦ ‖∑ᶠ k, ψ k z‖ / Metric.infDist z Γset ^ 2)
      (comap (fun z ↦ Metric.infDist z Γset) (𝓝 0) ⊓ principal Γsetᶜ) (𝓝 0))
    (hderiv : Tendsto (fun z ↦ ‖fderiv ℝ (fun w ↦ ∑ᶠ k, ψ k w) z‖ /
        Metric.infDist z Γset)
      (comap (fun z ↦ Metric.infDist z Γset) (𝓝 0) ⊓ principal Γsetᶜ) (𝓝 0))
    (hsecond : Tendsto
      (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fun w ↦ ∑ᶠ k, ψ k w)) z‖)
      (comap (fun z ↦ Metric.infDist z Γset) (𝓝 0) ⊓ principal Γsetᶜ) (𝓝 0)) :
    StrongConvexOn Set.univ (1 - η)
      (fun y ↦ (1 / 2 : ℝ) * ‖y - C‖ ^ 2 +
        Γsetᶜ.indicator (fun w ↦ ∑ᶠ k, ψ k w) y) := by
  have hΨ : ContDiff ℝ 2
      (Γsetᶜ.indicator (fun w ↦ ∑ᶠ k, ψ k w)) :=
    _root_.contDiff_two_indicator_compl_finsum_of_decay Γset x ρ ψ hΓ hcluster hρ hρ0
      hballs hsupport hsmooth hvalue hderiv hsecond
  apply HessianPerturbation.strongConvexOn_halfNormSq_add_of_secondFDeriv_norm_le
    C (Γsetᶜ.indicator (fun w ↦ ∑ᶠ k, ψ k w)) η hΨ hη
  intro y
  exact _root_.norm_secondFDeriv_indicator_compl_finsum_le_of_tsupport_bound
    Γset x ρ ψ η hη_nonneg hΓ hcluster hρ hρ0 hballs hsupport hsmooth hbound
      hvalue hderiv y

end DisjointFinsum
