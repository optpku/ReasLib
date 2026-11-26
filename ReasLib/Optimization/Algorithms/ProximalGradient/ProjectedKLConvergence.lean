module

public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Optimization.Algorithms.ProximalGradient.ProjectedIndicator
public import ReasLib.Optimization.Algorithms.ProximalGradient.WithTopKLConvergence
public import ReasLib.Topology.Semicontinuity.WithTop

public section

open scoped Topology

/-- On a nonempty closed nonconvex set, a bounded projected-gradient sequence for a
`C¹` function with Lipschitz gradient converges as a whole if the indicator plus the
smooth term is a Kurdyka–Łojasiewicz objective and the inverse stepsizes are uniformly
bounded above and uniformly separated above the gradient Lipschitz constant.
Zero belongs to the domain-guarded limiting subdifferential of the objective at the limit. -/
theorem Set.tendsto_projected_gradient_critical {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {t : ℕ → ℝ} {Lh : NNReal} {tMin tMax : ℝ}
    (hNonempty : X.Nonempty) (hClosed : IsClosed X) (hNonconvex : ¬ Convex ℝ X)
    (hSmooth : ContDiff ℝ 1 h) (hLip : LipschitzWith Lh (gradient h))
    (hKL : KurdykaLojasiewicz.IsKL (fun y ↦ X.indicatorTop y + WithTop.some (h y)))
    (hBounded : Bornology.IsBounded (Set.range x))
    (hGap : (Lh : ℝ) < tMin) (hLower : ∀ k, tMin ≤ t k) (hUpper : ∀ k, t k ≤ tMax)
    (hRun : ∀ k, x (k + 1) ∈ X.metricProjection (x k - (t k)⁻¹ • gradient h (x k))) :
    ∃ limit, Filter.Tendsto x Filter.atTop (𝓝 limit) ∧
      0 ∈ Subdifferential.limitingOnDomain
        (fun y ↦ X.indicatorTop y + WithTop.some (h y)) limit := by
  -- The uniform lower bound makes each projection update a proximal update.
  have hStep (k : ℕ) : 0 < t k := (Lh.coe_nonneg.trans_lt hGap).trans_le (hLower k)
  have hProx :=
    (Moreau.proximalGradient_indicatorTop_iff X h t x hNonempty hClosed hNonconvex hSmooth
      hStep).mpr hRun
  -- The indicator is bounded below by zero.
  have hBelow : BddBelow (Set.range X.indicatorTop) := by
    use 0
    rintro _ ⟨point, rfl⟩
    exact X.indicatorTop_nonneg point
  exact Moreau.tendsto_prox_gradient_critical hSmooth hLip
    (Set.isProper_indicatorTop_iff.mpr hNonempty) (hClosed.lowerSemicontinuous_indicatorTop)
    hBelow hKL hBounded hGap hLower hUpper hProx
