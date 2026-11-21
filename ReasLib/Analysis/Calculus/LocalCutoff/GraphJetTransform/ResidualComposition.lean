module

public import Mathlib.Analysis.Normed.Group.Real
public import ReasLib.Analysis.Normed.FiniteSum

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

end LocalCutoff.GraphTransform
