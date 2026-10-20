module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

@[expose] public section

open scoped BigOperators

/- EuclideanSpace.l1Norm
The Euclidean `ℓ¹` norm on a finite product, specializing to `ℝ^n` when `ι = Fin n`. -/
#check (EuclideanSpace.l1Norm :
  ∀ {ι : Type*} [Fintype ι], EuclideanSpace ℝ ι → ℝ)

/- EuclideanSpace.l1Norm_eq_sum_abs
The Euclidean `ℓ¹` norm is the finite sum of the coordinate absolute values. -/
#check (EuclideanSpace.l1Norm_eq_sum_abs :
  ∀ {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι),
    EuclideanSpace.l1Norm x = ∑ i, |x i|)

/-- Textbook notation for the Euclidean `ℓ¹` norm on a finite product. -/
notation "‖" x "‖₁" => EuclideanSpace.l1Norm x
