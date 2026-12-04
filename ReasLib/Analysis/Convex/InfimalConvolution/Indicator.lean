module

public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

public section

open scoped Pointwise

/-- A sum of indicator costs is infinite as soon as one component is infeasible. -/
private theorem sum_extendedIndicator_eq_top {ι X : Type*} [Fintype ι]
    (C : ι → Set X) (u : ι → X) (h : ¬ ∀ i, u i ∈ C i) :
    ∑ i, extendedIndicator (C i) (u i) = ⊤ := by
  classical
  obtain ⟨j, hj⟩ := not_forall.mp h
  apply sum_eq_top_of_term_top Finset.univ (fun i ↦ extendedIndicator (C i) (u i)) (Finset.mem_univ j) (extendedIndicator_of_not_mem hj)
  intro i _
  by_cases hi : u i ∈ C i <;> simp [hi]

/-- Summing indicators imposes every set constraint simultaneously. -/
theorem sum_extendedIndicator_eq_iInter {ι X : Type*} [Fintype ι] (C : ι → Set X) :
    (fun x ↦ ∑ i, extendedIndicator (C i) x) = extendedIndicator (⋂ i, C i) := by
  funext x
  by_cases h : ∀ i, x ∈ C i
  · simp [h, Set.mem_iInter.mpr h]
  · rw [sum_extendedIndicator_eq_top C (fun _ ↦ x) h, extendedIndicator_of_not_mem (h ∘ Set.mem_iInter.mp)]

/-- Finite infimal convolution of indicators represents the Minkowski sum, including
the empty family whose sum is the singleton at zero. -/
theorem infimalConvolutionFamily_extendedIndicator {ι X : Type*} [Fintype ι] [AddCommMonoid X]
    (C : ι → Set X) :
    infimalConvolutionFamily (fun i ↦ extendedIndicator (C i)) = extendedIndicator (∑ i, C i) := by
  classical
  funext x
  by_cases h : x ∈ ∑ i, C i
  · rw [extendedIndicator_of_mem h]
    obtain ⟨u, hu, hx⟩ := (Set.mem_fintype_sum C x).mp h
    rw [infimalConvolutionFamily_apply]
    refine le_antisymm (sInf_le ?_) ?_
    · exact ⟨u, hx, by simp [hu]⟩
    apply le_sInf
    rintro _ ⟨v, _, rfl⟩
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : v i ∈ C i <;> simp [hi]
  · rw [extendedIndicator_of_not_mem h]
    apply top_unique
    apply le_sInf
    rintro _ ⟨v, hv, rfl⟩
    rw [sum_extendedIndicator_eq_top C v (fun hin ↦ h ((Set.mem_fintype_sum C x).mpr ⟨v, hin, hv⟩))]
