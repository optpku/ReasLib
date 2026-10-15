module


public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import ReasLib.Analysis.Convex.Cone

@[expose] public section

universe u

variable {E : Type u} [SMul ℝ E] {S : Set E}

/- Definition 2.11: a subset of a type with a real scalar action is a cone when it is closed
under multiplication by nonnegative real scalars. -/
#check (IsCone : Set E → Prop)

/- Definition 2.11: a set is a cone exactly when every nonnegative scalar multiple of each of
its points remains in the set. -/
#check (isCone_iff_smul_mem : IsCone S ↔ ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃x : E⦄, x ∈ S → a • x ∈ S)


def IsCone.toSubMulAction (hS : IsCone S) : SubMulAction NNReal E where
  carrier := S
  smul_mem' := fun _ _ hx ↦ hS hx



@[simp] theorem mem_toSubMulAction (hS : IsCone S) {x : E} :
    x ∈ hS.toSubMulAction ↔ x ∈ S :=
  Iff.rfl

-- Proof sketch: reinterpret nonnegative real scalars as `ℝ≥0` and use `NNReal.smul_def` to pass
-- between the canonical restricted scalar action and the textbook `0 ≤ a` formulation.
/-  A set is a cone exactly when every nonnegative scalar multiple of each of its points remains
in the set. -/
