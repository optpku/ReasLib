/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Removing a finite set of zeros

Normalizing a quotient in the sense of meromorphic functions fills all its
removable singularities at once. The factorization is local at every point
of the domain, so it also identifies derivatives on the boundary.
-/

public section

open Filter Set Topology WithTop.LinearOrderedAddCommGroup

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {f : 𝕜 → 𝕜}

/-- Factor all the vanishing orders at a finite collection of points out of
an analytic function. No openness or connectedness assumption on `U` is needed. -/
theorem AnalyticOnNhd.exists_factor_finset (hf : AnalyticOnNhd 𝕜 f U) (s : Finset 𝕜)
    (hs : ∀ z ∈ s, z ∈ U) (hfin : ∀ z ∈ s, analyticOrderAt f z ≠ ⊤) :
    ∃ g : 𝕜 → 𝕜, AnalyticOnNhd 𝕜 g U ∧ (∀ z ∈ s, g z ≠ 0) ∧
      ∀ z ∈ U, f =ᶠ[𝓝 z] fun w ↦ g w * ∏ a ∈ s, (w - a) ^ analyticOrderNatAt f a := by
  classical
  let P : 𝕜 → 𝕜 := fun w ↦ ∏ a ∈ s, (w - a) ^ analyticOrderNatAt f a
  have hP (z : 𝕜) : AnalyticAt 𝕜 P z :=
    Finset.analyticAt_fun_prod s fun _ _ ↦ (analyticAt_id.sub analyticAt_const).pow _
  have hPne (z : 𝕜) (hz : z ∉ s) : P z ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _
      (sub_ne_zero.mpr fun e ↦ hz (e.symm ▸ ha))
  have hm : MeromorphicOn (f / P) U :=
    fun z hz ↦ (hf z hz).meromorphicAt.div (hP z).meromorphicAt
  let g := toMeromorphicNFOn (f / P) U
  have hg : MeromorphicNFOn g U := meromorphicNFOn_toMeromorphicNFOn _ _
  have horder (z : 𝕜) (hz : z ∈ s) : meromorphicOrderAt g z = 0 := by
    have h := hf z (hs z hz)
    have hPord : meromorphicOrderAt P z = (analyticOrderNatAt f z : WithTop ℤ) := by
      unfold P
      rw [meromorphicOrderAt_fun_prod (f := fun a w ↦ (w - a) ^ analyticOrderNatAt f a)
        (fun _ _ ↦ ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt),
        Finset.sum_eq_single_of_mem z hz]
      · exact meromorphicOrderAt_pow_id_sub_const
      · intro a _ ha
        refine ((analyticAt_id.sub analyticAt_const).pow _).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr ?_
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ha))
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (hs z hz),
      meromorphicOrderAt_div h.meromorphicAt (hP z).meromorphicAt, hPord, h.meromorphicOrderAt_eq]
    have heq : analyticOrderAt f z = (analyticOrderNatAt f z : ℕ∞) :=
      (ENat.natCast_toNat (hfin z hz)).symm
    rw [heq, ENat.map_natCast, ← WithTop.coe_natCast, ← coe_sub, sub_self, WithTop.coe_zero]
  have ha : AnalyticOnNhd 𝕜 g U := by
    intro z hz
    by_cases hzs : z ∈ s
    · exact (hg hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (horder z hzs).ge
    · have hdiv : AnalyticAt 𝕜 (f / P) z := (hf z hz).div (hP z) (hPne z hzs)
      exact hdiv.congr (((hg hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        hdiv.meromorphicNFAt).mp (hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz)).symm
  refine ⟨g, ha, fun z hz ↦ (hg (hs z hz)).meromorphicOrderAt_eq_zero_iff.mp (horder z hz), ?_⟩
  intro z hz
  change f =ᶠ[𝓝 z] g * P
  apply ((hf z hz).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    ((ha z hz).mul (hP z)).meromorphicNFAt).mp
  have he : ∀ᶠ w in 𝓝[≠] z, w ∉ s := nhdsNE_le_cofinite z
    (show (s : Set 𝕜)ᶜ ∈ cofinite from s.finite_toSet.compl_mem_cofinite)
  filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, he] with w hw hw'
  exact (congrArg (· * P w) hw).trans (div_mul_cancel₀ _ (hPne w hw')) |>.symm

/-- Logarithmic differentiation of a finite product with variable multiplicities,
including the analytic factor left after the zeros have been removed. -/
theorem logDeriv_mul_prod_pow {ι : Type*} {s : Finset ι} {z : 𝕜} {p : ι → 𝕜 → 𝕜}
    (hf : DifferentiableAt 𝕜 f z) (hf₀ : f z ≠ 0)
    (hp : ∀ a ∈ s, DifferentiableAt 𝕜 (p a) z) (hp₀ : ∀ a ∈ s, p a z ≠ 0) (m : ι → ℕ) :
    logDeriv (fun w ↦ f w * ∏ a ∈ s, p a w ^ m a) z =
      logDeriv f z + ∑ a ∈ s, (m a : 𝕜) * logDeriv (p a) z := by
  let P := fun a w ↦ p a w ^ m a
  have hd (a) (ha : a ∈ s) : DifferentiableAt 𝕜 (P a) z := (hp a ha).pow _
  have hn (a) (ha : a ∈ s) : P a z ≠ 0 := pow_ne_zero _ (hp₀ a ha)
  change logDeriv (f * fun w ↦ ∏ a ∈ s, P a w) z = _
  rw [logDeriv_mul _ hf₀ (Finset.prod_ne_zero_iff.mpr hn) hf
    (DifferentiableAt.fun_finsetProd hd), logDeriv_fun_prod hn hd]
  exact congrArg (logDeriv f z + ·) (Finset.sum_congr rfl fun a ha ↦ logDeriv_fun_pow (hp a ha) _)
