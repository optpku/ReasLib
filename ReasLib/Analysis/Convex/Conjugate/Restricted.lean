module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Basic
public import ReasLib.Analysis.Convex.EffectiveDomain

public section

noncomputable section

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conjugate of a real-valued function `φ` restricted to `C` takes `y` to the
extended-real supremum over `x ∈ C` of the real differences `inner ℝ x y - φ x`. -/
@[expose]
def conjugateFunctional (C : Set E) (φ : E → ℝ) : E → EReal :=
  fun y ↦ sSup ((fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) '' C)

/-- At `y`, the restricted conjugate is the supremum of the image of `C` under
the extended-real coercion of `x ↦ inner ℝ x y - φ x`. -/
theorem conjugateFunctional_def (C : Set E) (φ : E → ℝ) (y : E) :
    conjugateFunctional C φ y =
      sSup ((fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) '' C) :=
  rfl

/-- On the whole space, the conjugate takes the supremum over the range of
`x ↦ ((inner ℝ x y - φ x : ℝ) : EReal)`. -/
theorem conjugateFunctional_univ_eq_sSup_range (φ : E → ℝ) (y : E) :
    conjugateFunctional Set.univ φ y =
      sSup (Set.range fun x : E ↦ ((inner ℝ x y - φ x : ℝ) : EReal)) := by
  rw [conjugateFunctional_def, Set.image_univ]

/-- The conjugate set is the effective domain of the restricted conjugate, consisting of
the points where its value is strictly below positive infinity. -/
@[expose]
def conjugateSet (C : Set E) (φ : E → ℝ) : Set E :=
  effective_domain (conjugateFunctional C φ)

/-- A point belongs to the conjugate set exactly when the restricted conjugate at that
point is strictly below positive infinity. -/
theorem mem_conjugateSet_iff (C : Set E) (φ : E → ℝ) (y : E) :
    y ∈ conjugateSet C φ ↔ conjugateFunctional C φ y < ⊤ :=
  Iff.rfl

end ConvexAnalysis
