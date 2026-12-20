/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Meromorphic.Order

/-!
# Zeros on compact sets

The finiteness argument uses punctured neighbourhoods. It works without
a choice of values at poles and without continuity on the compact set.
-/

public section

open Filter Set

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {K U : Set 𝕜}

/-- A meromorphic function of finite order at every point of a compact set
has only finitely many zeros there. -/
theorem MeromorphicOn.finite_zeroes (hf : MeromorphicOn f K) (hK : IsCompact K)
    (hord : ∀ z ∈ K, meromorphicOrderAt f z ≠ ⊤) :
    {z ∈ K | f z = 0}.Finite := by
  have h := hK.finite_sdiff_of_mem_codiscreteWithin
    (hf.eventually_codiscreteWithin_apply_ne_zero hord)
  exact h.subset fun _ hz ↦ ⟨hz.1, fun hne ↦ hne hz.2⟩

/-- On a connected analytic domain it suffices to exhibit one nonzero value. -/
theorem AnalyticOnNhd.finite_zeroes_of_isCompact (hf : AnalyticOnNhd 𝕜 f U)
    (hU : IsPreconnected U) {x : 𝕜} (hx : x ∈ U) (hne : f x ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) : {z ∈ K | f z = 0}.Finite := by
  have hm : MeromorphicOn f K := fun z hz ↦ (hf z (hKU hz)).meromorphicAt
  apply hm.finite_zeroes hK
  intro z hz
  rw [(hf z (hKU hz)).meromorphicOrderAt_eq, Ne, ENat.map_eq_top_iff]
  exact hf.analyticOrderAt_ne_top_of_isPreconnected hU hx (hKU hz)
    (by rw [(hf x hx).analyticOrderAt_eq_zero.mpr hne]; simp)

/-- At a zero of finite order the multiplicity as a natural number is positive. -/
theorem AnalyticAt.one_le_analyticOrderAt_toNat {z : 𝕜} (hf : AnalyticAt 𝕜 f z)
    (hz : f z = 0) (hfin : analyticOrderAt f z ≠ ⊤) :
    1 ≤ (analyticOrderAt f z).toNat := by
  refine Nat.pos_of_ne_zero fun h ↦ (hf.analyticOrderAt_eq_zero.mp ?_) hz
  rw [← ENat.natCast_toNat hfin, h, Nat.cast_zero]
