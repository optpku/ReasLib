module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.Real

@[expose] public section

variable {ι : Type*}

/-- The coordinate box in `ι → ℝ` with extended-real lower and upper bounds. -/
public def box (ℓ u : ι → EReal) : Set (ι → ℝ) :=
  {x | ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i}

notation "Box[" ℓ "," u "]" => box ℓ u

/-- A point lies in `Box[ℓ,u]` exactly when each coordinate lies between the corresponding
extended-real lower and upper bounds. -/
@[simp] public theorem mem_box_iff {ℓ u : ι → EReal} {x : ι → ℝ} :
    x ∈ Box[ℓ,u] ↔ ∀ i, ℓ i ≤ (x i : EReal) ∧ (x i : EReal) ≤ u i :=
  Iff.rfl

/-- The coordinate box `Box[ℓ,u]` is closed in the product coordinate space `ι → ℝ`. -/
public theorem isClosed_box (ℓ u : ι → EReal) : IsClosed (Box[ℓ,u] : Set (ι → ℝ)) := by
  let s : ι → Set ℝ := fun i ↦ ((fun x : ℝ ↦ (x : EReal)) ⁻¹' Set.Icc (ℓ i) (u i))
  have hs : ∀ i, IsClosed (s i) := by
    intro i
    exact (isClosed_Icc : IsClosed (Set.Icc (ℓ i) (u i))).preimage continuous_coe_real_ereal
  have hbox : (Box[ℓ,u] : Set (ι → ℝ)) = Set.pi Set.univ s := by
    ext x
    simp [s, mem_box_iff]
  rw [hbox]
  exact isClosed_set_pi fun i _ ↦ hs i

/-- With real endpoints, `Box[ℓ,u]` agrees with the pointwise interval `Set.Icc ℓ u`. -/
public theorem box_eq_Icc (ℓ u : ι → ℝ) :
    Box[(fun i ↦ (ℓ i : EReal)), fun i ↦ (u i : EReal)] = Set.Icc ℓ u := by
  ext x
  simp [Set.mem_Icc, Pi.le_def, forall_and]

end
