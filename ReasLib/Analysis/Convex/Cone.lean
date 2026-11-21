module

public import Mathlib.Data.NNReal.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.Topology.Defs.Basic

@[expose] public section

universe u

variable {E : Type u} [SMul ℝ E] {S : Set E}

/-- A subset of a type with a real scalar action is a cone when it is closed under
multiplication by nonnegative real scalars. -/
public def IsCone (S : Set E) : Prop :=
  ∀ ⦃a : NNReal⦄ ⦃x : E⦄, x ∈ S → a • x ∈ S

/-- A set is a cone exactly when every nonnegative real scalar multiple of each of its points
remains in the set. -/
public theorem isCone_iff_smul_mem :
    IsCone S ↔ ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x : E⦄, x ∈ S → a • x ∈ S := by
  constructor
  · intro hS a ha x hx
    change ((⟨a, ha⟩ : NNReal) • x) ∈ S
    exact hS hx
  · intro hS
    rintro ⟨a, ha⟩ x hx
    simpa [NNReal.smul_def] using! hS ha hx

/-- A cone defines a subaction of the nonnegative real scalars with the same underlying set. -/
public def IsCone.toSubMulAction (hS : IsCone S) : SubMulAction NNReal E where
  carrier := S
  smul_mem' := fun _ _ hx ↦ hS hx

/-- Membership in the subaction associated to a cone is membership in the original set. -/
@[simp] public theorem mem_toSubMulAction (hS : IsCone S) {x : E} :
    x ∈ hS.toSubMulAction ↔ x ∈ S :=
  Iff.rfl


namespace PointedCone

/-- A pointed cone is closed under multiplication by nonnegative real scalars. -/
theorem isCone {E : Type u} [AddCommGroup E] [Module ℝ E] (K : PointedCone ℝ E) : IsCone (K : Set E) := by
  intro a x hx
  exact K.smul_mem (by positivity) hx

end PointedCone

namespace Set

open scoped Pointwise

section

variable {E : Type u} [AddGroup E]

/-- A set in an additive group is salient when its intersection with its negative is contained
in `{0}`. -/
def IsSalient (K : Set E) : Prop :=
  K ∩ -K ⊆ ({0} : Set E)

/-- A set is salient exactly when its intersection with its negative is contained in `{0}`. -/
theorem isSalient_iff {K : Set E} :
    IsSalient K ↔ K ∩ -K ⊆ ({0} : Set E) := by
  rfl

end

section

variable {E : Type u} [TopologicalSpace E]

/-- A set in a topological space is solid when its interior is nonempty. -/
def IsSolidCone (K : Set E) : Prop :=
  (interior K).Nonempty

/-- A set is a solid cone exactly when its interior is nonempty. -/
theorem isSolidCone_iff {K : Set E} :
    IsSolidCone K ↔ (interior K).Nonempty := by
  rfl

end

end Set
