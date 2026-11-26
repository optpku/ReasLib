module

public import ReasLib.AlgebraicTopology.FundamentalGroup
public import ReasLib.Topology.Covering.PathConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

/-- A universal covering map is surjective, every point of the base has a path-connected evenly
covered neighborhood, and the total space is simply connected. -/
def IsUniversalCoveringMap (p : E → X) : Prop :=
  IsPathConnectedCoveringMap p ∧ SimplyConnectedSpace E

namespace IsUniversalCoveringMap

variable {p : E → X}

/-- A universal covering map is a path-connected covering map. -/
theorem isPathConnectedCoveringMap (hp : IsUniversalCoveringMap p) :
    IsPathConnectedCoveringMap p := hp.1

/-- A universal covering map is surjective. -/
theorem surjective (hp : IsUniversalCoveringMap p) : Function.Surjective p :=
  hp.1.surjective

/-- A universal covering map is a covering map in the sense of `IsCoveringMap`. -/
theorem isCoveringMap (hp : IsUniversalCoveringMap p) : IsCoveringMap p :=
  hp.1.isCoveringMap

/-- The total space of a universal covering map is simply connected. -/
theorem simplyConnectedSpace (hp : IsUniversalCoveringMap p) : SimplyConnectedSpace E := hp.2

end IsUniversalCoveringMap

/-- A path-connected covering of a path-connected total space is universal if its map on
fundamental groups at one point has trivial image. -/
theorem IsPathConnectedCoveringMap.isUniversalCoveringMap_of_range_eq_bot
    {B : Type u} [TopologicalSpace B] {E : Type u} [TopologicalSpace E]
    [PathConnectedSpace E] {p : C(E, B)}
    (hp : IsPathConnectedCoveringMap p) (e : E)
    (hbot : (FundamentalGroup.map p e).range = ⊥) :
    IsUniversalCoveringMap p := by
  refine ⟨hp, ?_⟩
  have hsub_e : Subsingleton (FundamentalGroup E e) := by
    let f : FundamentalGroup E e →* FundamentalGroup B (p e) := FundamentalGroup.map p e
    have hf : Function.Injective f := by
      simpa only [f] using! hp.isCoveringMap.fundamentalGroup_map_injective e
    -- Injectivity plus trivial image makes the based fundamental group at `e` trivial.
    rw [MonoidHom.range_eq_bot_iff] at hbot
    refine ⟨fun γ δ ↦ hf ?_⟩
    simpa only [f] using!
      (congrArg (fun g : FundamentalGroup E e →* FundamentalGroup B (p e) ↦ g γ) hbot).trans
        (congrArg (fun g : FundamentalGroup E e →* FundamentalGroup B (p e) ↦ g δ) hbot).symm
  have hsub : ∀ x : E, Subsingleton (FundamentalGroup E x) := fun x ↦ by
    let ex : FundamentalGroup E e ≃* FundamentalGroup E x :=
      FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := E) (x₀ := e) (x₁ := x)
    -- Path connectedness transports triviality of the loop group from `e` to every basepoint.
    refine ⟨fun γ δ ↦ ?_⟩
    have hpre : ex.symm γ = ex.symm δ := hsub_e.elim _ _
    simpa using congrArg ex hpre
  exact SimplyConnectedSpace.iff_pathConnected_subsingleton.mpr ⟨inferInstance, hsub⟩
