/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Real
public import ReasLib.Analysis.Normed.FiniteSum

/-!
# Uniform estimates for finite composition residuals

A residual is the principal term plus a finite sum over all branches except a
distinguished one. On a set of centers and within a fixed increment radius,
its norm is at most `ε` when the principal bound and the branch count times
the per-branch bound are each at most `ε / 2`. A pointwise transport identity
for the principal all-ones branch lets the same estimate use a bound on its
transported expression.
-/

public section

open scoped BigOperators

universe u v w

namespace LocalCutoff.GraphTransform

/-- Data for a finite composition residual on `K`, with a distinguished branch
kept separate from the other branches. The certificate records uniform norm
bounds for the principal term and each non-distinguished branch for increments
whose norm is less than the radius. -/
structure ResidualCompositionCertificate
    (ι : Type u) (Θ : Type v) (E : Type w)
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (K : Set Θ) where
  distinguished : ι
  principal : Θ → ℝ → E
  branch : ι → Θ → ℝ → E
  radius : ℝ
  principalBound : ℝ
  branchBound : ℝ
  principal_norm_le : ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < radius →
    ‖principal u t‖ ≤ principalBound
  branch_norm_le : ∀ i, i ≠ distinguished → ∀ u ∈ K, ∀ t : ℝ,
    ‖t‖ < radius → ‖branch i u t‖ ≤ branchBound

/-- Evaluate the residual by adding the principal term to the finite branch sum
with the distinguished summand replaced by zero. -/
def ResidualCompositionCertificate.residual
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    {K : Set Θ}
    (certificate : ResidualCompositionCertificate ι Θ E K) (u : Θ) (t : ℝ) : E :=
  certificate.principal u t +
    ∑ i, if i = certificate.distinguished then 0 else certificate.branch i u t

/-- On `K` and within the certificate radius, the residual has norm at most
`ε` if the principal bound and the bound per non-distinguished branch times
the number of those branches are each at most `ε / 2`. -/
theorem ResidualCompositionCertificate.norm_residual_le
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    {K : Set Θ}
    (certificate : ResidualCompositionCertificate ι Θ E K)
    (ε : ℝ)
    (hprincipal : certificate.principalBound ≤ ε / 2)
    (hbudget : ((Fintype.card ι : ℝ) - 1) * certificate.branchBound ≤ ε / 2) :
    ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < certificate.radius →
      ‖certificate.principal u t +
          ∑ i, if i = certificate.distinguished then 0 else certificate.branch i u t‖ ≤ ε := by
  intro u hu t ht
  exact residual_norm_le_of_principal_and_nonDistinguished certificate.distinguished
    (certificate.principal u t) (fun i ↦ certificate.branch i u t)
    certificate.branchBound ε ((certificate.principal_norm_le u hu t ht).trans hprincipal)
    (fun i hi ↦ certificate.branch_norm_le i hi u hu t ht) hbudget

/-- A coefficient-level transport certificate identifies the principal all-ones
branch with its transported predecessor expression at every center and real increment. -/
structure AllOnesBranchTransportCertificate
    (Θ : Type u) (E : Type v) [NormedAddCommGroup E] where
  principal : Θ → ℝ → E
  transported : Θ → ℝ → E
  principal_eq_transported : ∀ u t, principal u t = transported u t

/-- Construct the transport certificate that uses the given principal expression as
both the principal and transported maps. -/
@[expose] def AllOnesBranchTransportCertificate.ofPrincipal
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E]
    (principal : Θ → ℝ → E) : AllOnesBranchTransportCertificate Θ E where
  principal := principal
  transported := principal
  principal_eq_transported := fun _ _ ↦ rfl

/-- A uniform norm bound on the transported all-ones expression gives the same
bound on the principal branch at every center and real increment. -/
theorem AllOnesBranchTransportCertificate.principal_norm_le
    {Θ : Type u} {E : Type v} [NormedAddCommGroup E]
    (certificate : AllOnesBranchTransportCertificate Θ E)
    {C : ℝ} (htransport : ∀ u t, ‖certificate.transported u t‖ ≤ C) :
    ∀ u t, ‖certificate.principal u t‖ ≤ C := by
  intro u t
  rw [certificate.principal_eq_transported]
  exact htransport u t

/-- On `K` and for increments of norm strictly less than `radius`, the principal
branch plus the sum with the distinguished summand replaced by zero has norm
at most `ε` if the transported branch is bounded by `ε / 2` there, each other
branch is bounded by `δ` there, and `(Fintype.card ι - 1) * δ` in ℝ is at most `ε / 2`. -/
theorem residual_norm_le_of_allOnesTransport
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    (certificate : AllOnesBranchTransportCertificate Θ E)
    (distinguished : ι) (branches : ι → Θ → ℝ → E)
    (K : Set Θ) (radius ε δ : ℝ)
    (htransport : ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < radius →
      ‖certificate.transported u t‖ ≤ ε / 2)
    (hbranch : ∀ i, i ≠ distinguished → ∀ u ∈ K, ∀ t : ℝ,
      ‖t‖ < radius → ‖branches i u t‖ ≤ δ)
    (hbudget : ((Fintype.card ι : ℝ) - 1) * δ ≤ ε / 2) :
    ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < radius →
      ‖certificate.principal u t +
          ∑ i, if i = distinguished then 0 else branches i u t‖ ≤ ε := by
  intro u hu t ht
  apply residual_norm_le_of_principal_and_nonDistinguished distinguished
    (certificate.principal u t) (fun i ↦ branches i u t) δ ε
  · rw [certificate.principal_eq_transported]
    exact htransport u hu t ht
  · intro i hi
    exact hbranch i hi u hu t ht
  · exact hbudget

/-- If the composition principal agrees pointwise with the principal in the
transport certificate, a bound of `ε / 2` for the transported expression at
all increments on `K` suffices for the principal contribution. If the bound
per non-distinguished branch times the number of those branches is also at
most `ε / 2`, the residual has norm at most `ε` on `K` for increments of norm
strictly less than the composition radius. -/
theorem ResidualCompositionCertificate.norm_residual_le_of_allOnesTransport
    {ι : Type u} {Θ : Type v} {E : Type w}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    {K : Set Θ}
    (composition : ResidualCompositionCertificate ι Θ E K)
    (transport : AllOnesBranchTransportCertificate Θ E)
    (hprincipal_eq : ∀ u t, composition.principal u t = transport.principal u t)
    (ε : ℝ)
    (htransport : ∀ u ∈ K, ∀ t : ℝ, ‖transport.transported u t‖ ≤ ε / 2)
    (hbudget : ((Fintype.card ι : ℝ) - 1) * composition.branchBound ≤ ε / 2) :
    ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < composition.radius →
      ‖composition.principal u t +
          ∑ i, if i = composition.distinguished then 0 else composition.branch i u t‖ ≤ ε := by
  intro u hu t ht
  have hprincipal : ‖composition.principal u t‖ ≤ ε / 2 := by
    rw [hprincipal_eq, transport.principal_eq_transported]
    exact htransport u hu t
  exact residual_norm_le_of_principal_and_nonDistinguished composition.distinguished
    (composition.principal u t) (fun i ↦ composition.branch i u t)
    composition.branchBound ε hprincipal
    (fun i hi ↦ composition.branch_norm_le i hi u hu t ht) hbudget

end LocalCutoff.GraphTransform
