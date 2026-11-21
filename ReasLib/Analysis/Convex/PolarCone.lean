module

public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Dual
public import ReasLib.Analysis.Convex.Cone

@[expose] public section

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The polar cone of a set `K` consists of the algebraic linear functionals that are
nonpositive on every point of `K`: it is the negative of the dual cone of `K` under
the evaluation pairing. -/
def polar_cone (K : Set E) : PointedCone ℝ (Module.Dual ℝ E) :=
  -PointedCone.dual (Module.Dual.eval ℝ E) K

/-- Membership in the polar cone of `K` is equivalent to being nonpositive on every
point of `K`. -/
@[simp] lemma mem_polar_cone (K : Set E) (y : Module.Dual ℝ E) :
    y ∈ polar_cone K ↔ ∀ x ∈ K, y x ≤ 0 := by
  simp [polar_cone, PointedCone.mem_dual]

/-- The polar cone of `K` is the negative of the dual cone of `K` under the
evaluation pairing. -/
lemma polar_cone_eq_neg_dual (K : Set E) :
    polar_cone K = -PointedCone.dual (Module.Dual.eval ℝ E) K := rfl

end


namespace PointedCone

/-- The polar cone of a bundled pointed cone, viewed as a set in the dual space. -/
abbrev polarCone {E : Type u} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) : Set (Module.Dual ℝ E) :=
  polar_cone (K : Set E)

/-- Membership in the polar cone of a bundled pointed cone agrees with the underlying set view. -/
@[simp] theorem mem_polarCone {E : Type u} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) (y : Module.Dual ℝ E) :
    y ∈ K.polarCone ↔ y ∈ polar_cone (K : Set E) :=
  Iff.rfl

end PointedCone
