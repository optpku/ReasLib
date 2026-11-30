module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

public section

namespace ReasLib.Optimization.IntegerProgramming

/-- A subset of `ι → ℝ` is integral when it equals the convex hull of its integer-valued points. -/
def is_integral {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  P =
    convexHull ℝ
      (P ∩ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z))

/-- A set of real-valued functions is integral exactly when it equals the convex hull of its integer-valued points. -/
theorem is_integral_iff {ι : Type*} {P : Set (ι → ℝ)} :
    is_integral P ↔
      P =
        convexHull ℝ
          (P ∩ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z)) :=
  Iff.rfl

/-- Every integral set of real-valued functions is convex. -/
theorem is_integral.convex {ι : Type*} {P : Set (ι → ℝ)} (hP : is_integral P) :
    Convex ℝ P := by
  rw [hP]
  exact convex_convexHull ℝ _

end ReasLib.Optimization.IntegerProgramming
