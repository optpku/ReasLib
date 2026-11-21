module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Util.Notation3

@[expose] public section

noncomputable section

universe u v

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddZeroClass (Ei i)]

scoped[BlockUpdate] notation "𝒰[" i "]" =>
  @Pi.single _ _ _ (Classical.decEq _) i

/-- Updating only the `i`-th block of `x` by the displacement `d`, equivalently `x + Pi.single i d`. -/
def block_coordinate_update
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) : (i : ι) → Ei i :=
  x + @Pi.single ι Ei (fun _ ↦ inferInstance) (Classical.decEq ι) i d

-- Proof sketch: in the updated block we add the inserted displacement `d` to `x i`.
/-- The `i`-th coordinate of the one-block update is `x i + d`. -/
@[simp] theorem block_coordinate_update_apply_same
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_update x i d i = x i + d := by
  -- At the updated coordinate, `Pi.single` contributes exactly the inserted displacement.
  classical
  simp [block_coordinate_update]

-- Proof sketch: away from the updated block the inserted displacement vanishes.
/-- Away from the updated block, `block_coordinate_update` agrees with the original point. -/
@[simp] theorem block_coordinate_update_apply_ne
    (x : (i : ι) → Ei i) {i j : ι} (d : Ei i) (hji : j ≠ i) :
    block_coordinate_update x i d j = x j := by
  -- Away from the chosen block, `Pi.single` vanishes.
  classical
  simp [block_coordinate_update, hji]

-- Proof sketch: compare `block_coordinate_update x i d` and `Function.update x i (x i + d)`
-- coordinatewise; both agree with `x i + d` at the active block and with `x` elsewhere.
/-- Updating block `i` by the displacement `d` is the same as `Function.update` at the new block
value `x i + d`. -/
theorem block_coordinate_update_eq_update
    [DecidableEq ι]
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_update x i d =
      Function.update x i (x i + d) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [block_coordinate_update]
  · simp [block_coordinate_update, Function.update, hj]

end
