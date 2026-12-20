/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.Basic

/-! # Analytic uniqueness from a submersion -/

public section

open Filter Topology

/-- A submersion maps a neighbourhood onto a neighbourhood. An entire map
vanishing on that image vanishes everywhere. -/
theorem AnalyticOnNhd.eq_zero_of_submersion {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {f' : E →L[ℂ] F} {a : E}
    (hg : AnalyticOnNhd ℂ g .univ) (hf : HasStrictFDerivAt f f' a) (h : f'.range = ⊤)
    (h0 : ∀ᶠ x in 𝓝 a, g (f x) = 0) (y : F) : g y = 0 :=
  congrFun (hg.eq_of_eventuallyEq (analyticOnNhd_const (v := (0 : G))) ((hf.map_nhds_eq_of_surj h).ge h0)) y

end
