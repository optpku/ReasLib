/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Gaussian.Product
public import ReasLib.MeasureTheory.Constructions.Matrix
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Measure-preserving matrix coordinates from a Gaussian quadratic form -/

public section

open Fintype Module Matrix

namespace MeasureTheory.IsGaussianVolume

variable {V : Type*} [MeasureSpace V] {q : V → ℝ} {a : ℝ}
  {m n : Type*} [Fintype m] [Fintype n]

/-- Matrix coordinates carry the product Gaussian, with one factor per entry. -/
theorem matrix [SigmaFinite (volume : Measure V)]
    (h : IsGaussianVolume volume a q) :
    IsGaussianVolume (volume : Measure (Matrix m n V)) (a * card n * card m)
      (fun x ↦ ∑ i, ∑ j, q (x i j)) :=
  h.pi.pi

/-- A rectangular array of real coordinates of the right dimension identifies the given
Haar measure with product volume as soon as it takes the quadratic form to a sum of squares. -/
theorem exists_measurePreserving_equiv [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
    (h : IsGaussianVolume volume a q) (f : Matrix m n ℝ →ₗ[ℝ] V)
    (hf : ∀ y, q (f y) = ∑ i, ∑ j, y i j ^ 2)
    (hd : finrank ℝ (Matrix m n ℝ) = finrank ℝ V) :
    ∃ e : V ≃ₗ[ℝ] Matrix m n ℝ, MeasurePreserving e ∧ ⇑e.symm = f := by
  let e := f.linearEquivOfInjective ((injective_iff_map_eq_zero f).2 fun _ z ↦ ext (by
    simpa [← z, hf, Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_nonneg, sq_nonneg] using hf 0)) hd
  refine ⟨e.symm, h.measurePreserving realSq.matrix e.symm ?_, rfl⟩
  intro x
  rw [← hf]
  exact congrArg q (e.apply_symm_apply x)

end MeasureTheory.IsGaussianVolume

end
