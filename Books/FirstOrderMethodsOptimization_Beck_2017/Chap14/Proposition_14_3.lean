module

public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Analysis.Convex.StrongDualSubdifferential

universe u

section

open Filter
open scoped Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Proposition 14.3: lower semicontinuity bounds the value at the limit point by the
`liminf` along any convergent sequence. -/
#check (_root_.lowerSemicontinuous_value_le_liminf_along_sequence :
    ∀ (h : E → EReal) (hclosed : LowerSemicontinuous h) {b : ℕ → E} {bBar : E}
    (hb : Tendsto b atTop (𝓝 bBar)),
    h bBar ≤ Filter.liminf (fun k ↦ h (b k)) atTop)

/- Helper for Proposition 14.3: the dual pairing term appearing in the subgradient inequality
converges in `EReal` along the limiting subgradient and base-point sequences. -/
#check (_root_.tendsto_subgradient_pairing_ereal :
    ∀ (a : ℕ → StrongDual ℝ E) (b : ℕ → E) {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar)) (hb : Tendsto b atTop (𝓝 bBar)),
    Tendsto (fun k ↦ (((a k) (z - b k) : ℝ) : EReal)) atTop
      (𝓝 (((aBar (z - bBar) : ℝ) : EReal))))

/- Helper for Proposition 14.3: strong-dual subgradient membership rewrites to the pointwise
support inequality on every point of the effective domain. -/
#check (_root_.pointwise_subgradient_bound_on_effective_domain :
    ∀ (h : E → EReal) {x z : E} {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ h(x)) (hz : z ∈ effective_domain h),
    h x + (((g (z - x) : ℝ) : EReal)) ≤ h z)

section

variable {u : ℕ → EReal} {c : EReal} (huc : ∀ᶠ k in atTop, u k ≤ c)

/- Helper for Proposition 14.3: an eventual upper bound by a constant forces the `liminf`
to stay below that constant. -/
#check (Filter.liminf_le_of_frequently_le' huc.frequently : Filter.liminf u atTop ≤ c)

end

/- Helper for Proposition 14.3: the limit support value is bounded below by the `liminf`
of the support sequence. -/
#check (_root_.limit_support_liminf_lower_bound :
    ∀ (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)),
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤
      Filter.liminf (fun k ↦ h (b k) + (((a k) (z - b k) : ℝ) : EReal)) atTop)

/- Helper for Proposition 14.3: after passing the pointwise subgradient inequality to the limit,
the limit pair `(aBar, bBar)` still satisfies the supporting inequality at every point of the
effective domain. -/
#check (_root_.limit_subgradient_inequality_on_effective_domain :
    ∀ (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar))
    (hz : z ∈ effective_domain h),
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤ h z)

/- Helper for Proposition 14.3: the limit base point still lies in the effective domain. -/
#check (_root_.limit_basepoint_mem_effective_domain :
    ∀ (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)),
    bBar ∈ effective_domain h)

/- Proposition 14.3: if each `a k` belongs to the subdifferential of a lower semicontinuous
extended-real-valued function `h` at `b k`, and `a k → aBar`, `b k → bBar`, then `aBar` belongs
to the subdifferential of `h` at `bBar`. -/
#check (_root_.mem_strongDualSubdifferential_of_tendsto_subgradient_sequences :
    ∀ (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)),
    aBar ∈ ∂ₛ h(bBar))

end
