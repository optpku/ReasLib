/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.FundamentalGroup
public import ReasLib.Topology.Covering.PathConnected
public import ReasLib.Topology.Covering.PathLifting
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Universal covering maps and their fibers

A universal covering map is a path-connected covering map with simply connected
total space. Fixing a point upstairs identifies the fiber over its image with
the fundamental group of the base at that image. The bijection sends a loop
class to the endpoint of its lift from the chosen point.

For a path-connected covering with path-connected total space, triviality of
the induced fundamental-group image at one point suffices for universality.
Local path connectedness of the total space descends to the base.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Sections 2 and 8.
-/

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

/-- Local path connectedness descends from the total space of a universal cover to its base
because the covering projection is a surjective quotient map. -/
theorem locallyPathConnectedSpace_base [LocallyPathConnectedSpace E]
    (hp : IsUniversalCoveringMap p) : LocallyPathConnectedSpace X := by
  -- The universal covering projection is a surjective quotient map from a locally
  -- path-connected space, so local path connectedness descends to the base.
  exact (hp.isCoveringMap.isQuotientMap hp.surjective).locallyPathConnectedSpace

/-- The total space of a universal covering map is simply connected. -/
theorem simplyConnectedSpace (hp : IsUniversalCoveringMap p) : SimplyConnectedSpace E := hp.2

/-- Every point in the fiber over `p e` occurs as the endpoint of a lift from `e` of a
based loop. -/
private theorem fundamentalGroupToFiber_surjective (hp : IsUniversalCoveringMap p) (e : E) :
    Function.Surjective (fun γ : FundamentalGroup X (p e) ↦
      hp.isCoveringMap.monodromy γ.toPath ⟨e, rfl⟩) := by
  intro z
  have hpath := (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp hp.simplyConnectedSpace).1
  let Γ : Path.Homotopic.Quotient e z.1 :=
    Path.Homotopic.Quotient.mk (@PathConnectedSpace.somePath E _ hpath e z.1)
  let γ := Γ.map ⟨p, hp.isCoveringMap.continuous⟩
  have hz : p z.1 = p e := Set.mem_singleton_iff.mp ((Set.mem_preimage (f := p)).mp z.2)
  refine ⟨FundamentalGroup.fromPath (γ.cast rfl hz.symm), ?_⟩
  -- Casting the projected loop back to the projected endpoints recovers the projected path.
  have hcast : (γ.cast rfl hz.symm).cast rfl hz = γ := by
    simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := z) Γ hcast.symm

/-- Monodromy from a chosen lift `e` in a universal cover identifies the fundamental group at
`p e` with the fiber over `p e`. -/
@[no_expose] noncomputable def fundamentalGroupFiberEquiv (hp : IsUniversalCoveringMap p)
    (e : E) : FundamentalGroup X (p e) ≃ p ⁻¹' {p e} :=
  Equiv.ofBijective (fun γ ↦ hp.isCoveringMap.monodromy γ.toPath ⟨e, rfl⟩)
    ⟨by
      intro γ δ h
      have hpaths : γ.toPath = δ.toPath :=
        @IsCoveringMap.monodromy_injective_of_simplyConnected E X _ _ hp.simplyConnectedSpace
          p hp.isCoveringMap (p e) (p e) ⟨e, rfl⟩ γ.toPath δ.toPath h
      exact congrArg (FundamentalGroup.fromPath (x := p e)) hpaths,
      fundamentalGroupToFiber_surjective hp e⟩

/-- The universal-cover fiber equivalence sends a loop class to the endpoint of its lift
starting at `e`. -/
theorem fundamentalGroupFiberEquiv_apply (hp : IsUniversalCoveringMap p) (e : E)
    (γ : FundamentalGroup X (p e)) :
    hp.fundamentalGroupFiberEquiv e γ = hp.isCoveringMap.monodromy γ.toPath ⟨e, rfl⟩ := by
  simp [fundamentalGroupFiberEquiv, Equiv.ofBijective]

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
