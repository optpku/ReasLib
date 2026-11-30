module

public import ReasLib.Analysis.Convex.TangentCone
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Group.Basic
import ReasLib.Analysis.Convex.Topology

universe u

open scoped Pointwise

namespace Set

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a convex set `C` with nonempty interior in a real normed space, a point `x ∈ C`
lies in the interior of `C` if and only if its tangent cone is the whole space. -/
public theorem mem_interior_iff_tangentCone_eq_univ_of_convex {C : Set E} {x : E}
    (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty)
    (hx : x ∈ C) :
    x ∈ interior C ↔ tangentCone C x = (univ : Set E) := by
  let D : Set E := C - ({x} : Set E)
  have hD_convex : Convex ℝ D := hC_convex.sub (convex_singleton x)
  have hD_eq : D = Homeomorph.subRight x '' C := by
    ext z
    constructor
    · rintro ⟨y, hy, w, hw, rfl⟩
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact Set.sub_mem_sub hy (Set.mem_singleton x)
  have hD_interior : interior D = (fun y ↦ y - x) '' interior C := by
    rw [hD_eq]
    exact ((Homeomorph.subRight x).image_interior C).symm
  have hD_int_nonempty : (interior D).Nonempty := by
    rw [hD_interior]
    exact hC_int_nonempty.image (fun y ↦ y - x)
  have h03 : 0 ∈ interior D ↔ closure (cone D) = (univ : Set E) :=
    (zero_mem_interior_tfae_cone_interior_cone_closure_eq_univ hD_convex hD_int_nonempty).out 1 4
  have hx0 : x ∈ interior C ↔ 0 ∈ interior D := by
    rw [hD_interior]
    constructor
    · intro hx_int
      exact ⟨x, hx_int, sub_self x⟩
    · rintro ⟨y, hy, hyx⟩
      exact (sub_eq_zero.mp hyx) ▸ hy
  rw [tangentCone_of_mem hx]
  exact hx0.trans h03

end Set
