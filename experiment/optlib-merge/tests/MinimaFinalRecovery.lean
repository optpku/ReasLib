import ReasLib.Analysis.Convex.StrictQuasiconvex
import Mathlib.Order.CompleteLattice.Basic
noncomputable section
open Set
set_option linter.unusedSectionVars false
namespace OptlibRecovery.MinimaFinal
section Infimum
variable {E F:Type*} [CompleteLinearOrder F]
private lemma l0 {f : E → F}(y : F) (h : (f ⁻¹' Set.Iic y).Nonempty) :
    sInf {f x | x ∈ f ⁻¹' Set.Iic y} = sInf {f x | x : E} := by
  apply le_antisymm
  · apply sInf_le_sInf_of_isCoinitialFor
    rintro z ⟨x,rfl⟩
    by_cases hx : f x≤y
    · exact ⟨f x,⟨x,hx,rfl⟩,le_rfl⟩
    · obtain ⟨u,hu⟩ := h
      exact ⟨f u,⟨u,hu,rfl⟩,hu.trans (le_of_lt (lt_of_not_ge hx))⟩
  · apply sInf_le_sInf
    rintro z ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
end Infimum
section Definition
variable {E F:Type*} [AddCommMonoid E] [CompleteLinearOrder F]
def strong_quasi (f : E → F) (𝕜 : Type*) [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 E] : Prop :=
  ∀ ⦃x⦄, ∀ ⦃y⦄, x ≠ y → ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1
    → f ((a • x : E) + (b • y : E)) < max (f x) (f y)

theorem strong_quasi_iff (f:E→F) (𝕜:Type*) [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 E] :
    strong_quasi f 𝕜 ↔ StrictQuasiconvexOn 𝕜 univ f := by
  constructor
  · intro h
    refine ⟨convex_univ,?_⟩
    intro x hx y hy hxy a b ha hb hab
    exact h hxy ha hb hab
  · intro h x y hxy a b ha hb hab
    exact h.2 (mem_univ x) (mem_univ y) hxy ha hb hab
end Definition
section Uniqueness
variable {E F 𝕜:Type*} [AddCommMonoid E] [CompleteLinearOrder F]
variable [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DenselyOrdered 𝕜] [Module 𝕜 E]
variable {f:E→F}
theorem isMinOn_unique {x y : E} (hf' : strong_quasi f 𝕜)
    (hx : IsMinOn f univ x) (hy : IsMinOn f univ y) : x = y := by
  exact ((strong_quasi_iff f 𝕜).mp hf').eq_of_isMinOn hx hy (mem_univ x) (mem_univ y)
end Uniqueness
end OptlibRecovery.MinimaFinal
