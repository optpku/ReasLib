module

public import Mathlib.MeasureTheory.Constructions.Pi
public import ReasLib.MeasureTheory.Measure.Stieltjes

public section

open Set
open scoped BigOperators

namespace MeasureTheory.Measure

universe u

/-- For a finite dependent family of measurable spaces with σ-finite measures, there is a
unique σ-finite measure on the product measurable space whose mass on each measurable
rectangle is the product of the factor masses. -/
theorem existsUnique_sigmaFinite_pi
    {n : ℕ} {Ω : Fin n → Type u} [∀ i, MeasurableSpace (Ω i)]
    (μs : ∀ i, Measure (Ω i)) (hμs : ∀ i, SigmaFinite (μs i)) :
    ∃! μ : Measure ((i : Fin n) → Ω i),
      SigmaFinite μ ∧
        ∀ s : ∀ i, Set (Ω i), (∀ i, MeasurableSet (s i)) →
          μ (univ.pi s) = ∏ i, μs i (s i) := by
  refine ⟨Measure.pi μs, ⟨@Measure.pi.sigmaFinite _ _ _ _ μs hμs, ?_⟩, ?_⟩
  · intro s _
    exact @Measure.pi_pi _ _ _ _ μs hμs s
  · intro ν hν
    exact (@Measure.pi_eq _ _ _ _ μs hμs ν hν.2).symm

/-- Agreement with the product of the side masses on all half-open coordinate rectangles
determines the finite product measure when each factor is spanned by half-open intervals
of finite mass. -/
theorem pi_eq_of_Ioc
    {n : ℕ} (μs : Fin n → Measure ℝ)
    (hspan :
      ∀ i, (μs i).FiniteSpanningSetsIn {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S})
    {ν : Measure (Fin n → ℝ)}
    (hν : ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
      ν (univ.pi fun i ↦ Ioc (a i) (b i)) = ∏ i, μs i (Ioc (a i) (b i))) :
    Measure.pi μs = ν := by
  refine Measure.pi_eq_generateFrom (μ := μs)
    (C := fun _ ↦ {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S})
    (fun _ ↦ (borel_eq_generateFrom_Ioc ℝ).symm)
    (fun _ ↦ isPiSystem_Ioc (α := ℝ) id id) hspan ?_
  intro s hs
  change ∀ i, ∃ l u : ℝ, l < u ∧ Ioc l u = s i at hs
  choose a b hab hEq using hs
  have hSides : (fun i ↦ Ioc (a i) (b i)) = s := funext hEq
  rw [← hSides]
  exact hν a b hab

/-- For a finite family of real Borel measures, each finite or Lebesgue–Stieltjes,
there is a unique σ-finite measure on `Fin n → ℝ` whose mass on every half-open rectangle
with strictly ordered endpoints is the product of the one-dimensional interval masses. -/
theorem existsUnique_sigmaFinite_pi_of_finite_or_stieltjes
    (n : ℕ) (μs : Fin n → Measure ℝ) (hμs : ∀ i, IsFiniteOrStieltjes (μs i)) :
    ∃! μ : Measure (Fin n → ℝ),
      SigmaFinite μ ∧
        ∀ a b : Fin n → ℝ, (∀ i, a i < b i) →
          μ (univ.pi fun i ↦ Ioc (a i) (b i)) = ∏ i, μs i (Ioc (a i) (b i)) := by
  have hspan :
      ∀ i, (μs i).FiniteSpanningSetsIn {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} :=
    fun i ↦ (hμs i).finiteSpanningSetsIn_Ioc
  refine ⟨Measure.pi μs, ⟨(Measure.FiniteSpanningSetsIn.pi hspan).sigmaFinite, ?_⟩, ?_⟩
  · intro a b _
    exact @Measure.pi_pi _ _ _ _ μs (fun i ↦ (hμs i).sigmaFinite) (fun i ↦ Ioc (a i) (b i))
  · intro ν hν
    exact (pi_eq_of_Ioc μs hspan hν.2).symm

end MeasureTheory.Measure
