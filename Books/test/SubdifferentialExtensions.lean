import ReasLib.Analysis.Calculus.Subdifferential.Frechet.EReal
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Convex
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.FiniteDimensional
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Representation
import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
import ReasLib.MergeRecovery.PrivateAccess

open Set Filter Topology InnerProductSpace

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E} {p : StrongDual ℝ E}
example : frechetSubdifferential (fun y => (f y : EReal)) x =
    frechetSubdifferentialAt f x := frechetSubdifferential_coe f x
example {g : E → EReal} (hx : g x = ⊥) : frechetSubdifferential g x = ∅ :=
  frechetSubdifferential_eq_empty_of_eq_bot hx
example {g : E → EReal} (hx : g x = ⊤) : frechetSubdifferential g x = ∅ :=
  frechetSubdifferential_eq_empty_of_eq_top hx
example (hp : p ∈ frechetSubdifferentialAt f x) :
    p ∈ strongLimitingSubdifferentialAt f x :=
  frechetSubdifferentialAt_subset_strongLimitingSubdifferentialAt f x hp
example (hp : p ∈ strongLimitingSubdifferentialAt f x) :
    p ∈ weakStarLimitingSubdifferentialAt f x :=
  strongLimitingSubdifferentialAt_subset_weakStarLimitingSubdifferentialAt f x hp
example : p ∈ strongLimitingSubdifferentialAt f x ↔
    (x,f x,p) ∈ closure {a : E × ℝ × StrongDual ℝ E |
      a.2.1 = f a.1 ∧ a.2.2 ∈ frechetSubdifferentialAt f a.1} :=
  mem_strongLimitingSubdifferentialAt_iff_mem_closure
example (hf : ConvexOn ℝ univ f) :
    strongLimitingSubdifferentialAt f x = subdifferentialAt f x :=
  hf.strongLimitingSubdifferentialAt_eq_subdifferentialAt
end Normed

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → ℝ} {x v : H}
example (hv : v ∈ innerProductLimitingSubdifferentialAt f x) :
    toDualMap ℝ H v ∈ strongLimitingSubdifferentialAt f x :=
  mem_strongLimitingSubdifferentialAt_toDualMap hv
example : innerProductFrechetSubdifferentialAt f x = (toDualMap ℝ H) ⁻¹' frechetSubdifferentialAt f x := rfl
example : innerProductSubdifferentialAt f x = (toDualMap ℝ H) ⁻¹' subdifferentialAt f x := rfl
example {g : H → EReal} : innerProductSubdifferential g x = (toDualMap ℝ H) ⁻¹' strongDualSubdifferential g x := rfl
example {s : Set H} : innerProductSubdifferentialWithinAt f s x =
    (toDualMap ℝ H) ⁻¹' subdifferentialWithinAt f s x := rfl
example [CompleteSpace H] : v ∈ innerProductLimitingSubdifferentialAt f x ↔
    toDualMap ℝ H v ∈ strongLimitingSubdifferentialAt f x :=
  mem_innerProductLimitingSubdifferentialAt_iff
end InnerProduct

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (x : E) : strongLimitingSubdifferentialAt f x =
    weakStarLimitingSubdifferentialAt f x :=
  strongLimitingSubdifferentialAt_eq_weakStarLimitingSubdifferentialAt_of_finiteDimensional f x

-- An extended-real indicator is not globally replaced by its real part.
noncomputable def pointIndicator (y : ℝ) : EReal := by
  classical
  exact if y = 0 then 0 else ⊤
example : frechetSubdifferential pointIndicator 0 = univ := by
  ext p
  simp only [mem_univ, iff_true]
  refine ⟨0,by simp [pointIndicator],?_⟩
  intro ε hε
  filter_upwards [] with y
  by_cases hy : y = 0
  · simp [pointIndicator,hy]
  · simp [pointIndicator,hy]

-- At a zero-dimensional point no nontrivial punctured-neighborhood assumption is needed.
example (f : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    frechetSubdifferential (fun y => (f y : EReal)) x = frechetSubdifferentialAt f x :=
  frechetSubdifferential_coe f x
