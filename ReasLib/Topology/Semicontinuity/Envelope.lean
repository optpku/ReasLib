module

public import Mathlib.Topology.Instances.EReal.Lemmas

public section

universe u

open Set

namespace ERealFunction

variable {X : Type u} [TopologicalSpace X]

/-- The set of lower semicontinuous extended-real-valued functions lying pointwise below `f`. -/
def lowerSemicontinuousMinorants (f : X → EReal) : Set (X → EReal) :=
  {g | LowerSemicontinuous g ∧ g ≤ f}

/-- Membership in the lower semicontinuous minorant set means lower semicontinuity and a
pointwise upper bound by the given function. -/
theorem mem_lowerSemicontinuousMinorants_iff (f g : X → EReal) :
    g ∈ lowerSemicontinuousMinorants f ↔ LowerSemicontinuous g ∧ g ≤ f :=
  Iff.rfl

/-- The lower semicontinuous envelope of `f`, defined as the supremum of its lower
semicontinuous minorants in the function lattice. -/
noncomputable def lowerSemicontinuousEnvelope (f : X → EReal) : X → EReal :=
  sSup (lowerSemicontinuousMinorants f)

/-- The envelope evaluated at a point is the supremum of the values there of all minorants. -/
theorem lowerSemicontinuousEnvelope_apply (f : X → EReal) (x : X) :
    lowerSemicontinuousEnvelope f x =
      sSup ((fun g : X → EReal ↦ g x) '' lowerSemicontinuousMinorants f) := by
  change sSup (lowerSemicontinuousMinorants f) x =
    sSup ((fun g : X → EReal ↦ g x) '' lowerSemicontinuousMinorants f)
  exact sSup_apply_eq_sSup_image

end ERealFunction
