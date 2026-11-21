module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import ReasLib.MeasureTheory.MeasurableSpace.Cardinality

namespace EuclideanSpace

open scoped Cardinal

/-- In positive dimension, real Euclidean space has a subset that is not Borel measurable. -/
public theorem exists_notMeasurableSet (n : ℕ) [Fact (0 < n)] :
    ∃ s : Set (EuclideanSpace ℝ (Fin n)), ¬ MeasurableSet s := by
  apply MeasurableSpace.exists_notMeasurableSet_of_countablyGenerated
  let i : Fin n := ⟨0, Fact.out⟩
  rw [← Cardinal.mk_real]
  refine Cardinal.mk_le_of_injective (f := EuclideanSpace.single i) ?_
  intro x y h
  simpa only [EuclideanSpace.single, PiLp.single_eq_same] using
    congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h

/-- In positive dimension, the Borel subsets of real Euclidean space are not closed under
arbitrary unions, so they do not form a topology. -/
public theorem not_forall_measurableSet_sUnion (n : ℕ) [Fact (0 < n)] :
    ¬ ∀ A : Set (Set (EuclideanSpace ℝ (Fin n))),
        (∀ s ∈ A, MeasurableSet s) → MeasurableSet (⋃₀ A) := by
  intro h
  obtain ⟨V, hV⟩ := exists_notMeasurableSet n
  apply hV
  have hUnion := h ((fun x ↦ {x}) '' V) (by
    rintro _ ⟨x, _, rfl⟩
    exact MeasurableSet.singleton x)
  rwa [Set.sUnion_image, Set.biUnion_of_singleton] at hUnion

/-- Real Euclidean space in positive dimension is uncountable, since placing a real number
in the first coordinate gives an injection from `ℝ`. -/
private theorem not_countable_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ Countable (EuclideanSpace ℝ (Fin n)) := by
  let i0 : Fin n := ⟨0, hn⟩
  have hsingle : Function.Injective (EuclideanSpace.single i0 : ℝ → EuclideanSpace ℝ (Fin n)) := by
    intro x y hxy
    simpa only [EuclideanSpace.single, PiLp.single_eq_same] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) hxy
  exact hsingle.uncountable.not_countable

/-- In positive finite dimension, real Euclidean space and `ℝ`, each equipped with its Borel
σ-algebra, are measurably equivalent by the Borel Isomorphism Theorem. -/
@[expose] public noncomputable def measurableEquivReal {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable (by exact not_countable_of_pos hn)
    (by exact not_countable)

end EuclideanSpace

namespace Measurable

universe u

/-- For measurable Euclidean-valued maps `f` and `g` and a measurable real-valued map `h`,
the tuple consisting of their sum, their difference, the scalar multiple of `f` by `h`,
and the scalar multiple of `f` by the total real inverse of `h` is measurable. -/
public theorem euclidean_add_sub_smul_inv_smul
    {Ω : Type u} [MeasurableSpace Ω] {n : ℕ}
    {h : Ω → ℝ} {f g : Ω → EuclideanSpace ℝ (Fin n)}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ (f ω + g ω, f ω - g ω, h ω • f ω, (h ω)⁻¹ • f ω) := by
  fun_prop

end Measurable
