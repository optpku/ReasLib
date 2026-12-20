/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Covering.Component

/-!
# Pullbacks of covering maps

Pulling back a path-connected covering `p : E → B` along a continuous map
`f : A → B` gives a surjective covering of `A`. The inverse image under `f`
of an evenly covered open neighborhood inherits a trivialization with the
same discrete model fiber.

If `A` is locally path connected, the pullback has path-connected evenly
covered neighborhoods. If `A` is also connected, the projection from each
connected component of the pullback is again a path-connected covering map.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 3, Section 1.
-/

public section

universe u v w

variable {E : Type u} {A : Type v} {B : Type w}
variable [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]

namespace Function.Pullback

/-- The projection from a connected component of the pullback of `p` along `f` to the base `A`. -/
@[expose] def componentSnd (p : E → B) (f : C(A, B))
    (D : ConnectedComponents (Function.Pullback p f)) :
    { x : Function.Pullback p f // ConnectedComponents.mk x = D } → A :=
  fun x ↦ Function.Pullback.snd x.1

/-- The second projection on a pullback component evaluates on the underlying pullback point. -/
@[simp] theorem componentSnd_apply (p : E → B) (f : C(A, B))
    (D : ConnectedComponents (Function.Pullback p f))
    (x : { y : Function.Pullback p f // ConnectedComponents.mk y = D }) :
    componentSnd p f D x = Function.Pullback.snd x.1 := rfl

/-- The second projection from a pullback is continuous. -/
private theorem continuous_snd {p : E → B} (f : C(A, B)) :
    Continuous (fun x : Function.Pullback p f ↦ x.1.2) := by
  fun_prop

/-- An open neighborhood `V` of `f a` with a trivialization for `p` and discrete model fiber
`I` pulls back to the evenly covered neighborhood `f ⁻¹' V` of `a`. The trivialization
keeps the `A`-coordinate and uses the given trivialization on the `E`-coordinate. -/
theorem snd_isEvenlyCovered {p : E → B} (f : C(A, B)) (a : A)
    (I := p ⁻¹' ({f a} : Set B)) [DiscreteTopology I] {V : Set B}
    (haV : f a ∈ V) (hV : IsOpen V) (H : p ⁻¹' V ≃ₜ V × I)
    (hH : ∀ e, (H e).1.1 = p e) :
    IsEvenlyCovered (Function.Pullback.snd (f := p) (g := (f : A → B))) a I := by
  have hU : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
  have hqU : IsOpen ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' (f ⁻¹' V)) := by
    simpa using hU.preimage (continuous_snd f)
  let toFun :
      ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' (f ⁻¹' V)) →
        (f ⁻¹' V) × I :=
    fun x ↦
      let hxV : p x.1.1.1 ∈ V := by
        have hxU : f x.1.1.2 ∈ V := x.2
        simpa [x.1.2] using hxU
      (⟨x.1.1.2, x.2⟩, (H ⟨x.1.1.1, hxV⟩).2)
  let invBase : (f ⁻¹' V) × I → Function.Pullback p f :=
    fun y ↦
      let z : p ⁻¹' V := H.symm (⟨f y.1.1, y.1.2⟩, y.2)
      let hz : p z.1 = f y.1.1 := by
        have hzH : H z = (⟨f y.1.1, y.1.2⟩, y.2) := H.apply_symm_apply _
        simpa [hzH] using (hH z).symm
      ⟨(z.1, y.1.1), hz⟩
  have hInvMem :
      ∀ y : (f ⁻¹' V) × I,
        invBase y ∈ (fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' (f ⁻¹' V) := by
    intro y
    simp [invBase]
  let invFun :
      (f ⁻¹' V) × I →
        ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' (f ⁻¹' V)) :=
    fun y ↦ ⟨invBase y, hInvMem y⟩
  have hLeft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    let z : p ⁻¹' V := by
      have hxV : p x.1.1.1 ∈ V := by
        have hxU : f x.1.1.2 ∈ V := x.2
        simpa [x.1.2] using hxU
      exact ⟨x.1.1.1, hxV⟩
    have hzfst : (⟨f x.1.1.2, x.2⟩ : V) = (H z).1 := by
      apply Subtype.ext
      simpa [z, hH z] using x.1.2.symm
    have hzsymm : H.symm (⟨f x.1.1.2, x.2⟩, (H z).2) = z := by
      have hpair : (⟨f x.1.1.2, x.2⟩, (H z).2) = H z := Prod.ext hzfst rfl
      simp [hpair, z]
    ext <;> simp [toFun, invFun, invBase, z, hzsymm]
  have hRight : Function.RightInverse invFun toFun := by
    intro y
    simp [toFun, invFun, invBase]
  let e :
      ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' (f ⁻¹' V)) ≃ₜ
        (f ⁻¹' V) × I :=
    { toFun := toFun
      invFun := invFun
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := by
        dsimp [toFun]
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ hInvMem
        dsimp [invBase]
        fun_prop }
  refine ⟨inferInstance, f ⁻¹' V, haV, hU, hqU, e, ?_⟩
  intro x
  rfl

end Function.Pullback

namespace IsPathConnectedCoveringMap

/-- The second projection from the pullback of a path-connected covering map is surjective.
A point above `a` is obtained from a point of the fiber of `p` over `f a`. -/
theorem pullbackSnd_surjective {p : E → B} (hp : IsPathConnectedCoveringMap p) (f : C(A, B)) :
    Function.Surjective (Function.Pullback.snd (f := p) (g := (f : A → B))) := by
  intro a
  rcases hp.surjective (f a) with ⟨e, he⟩
  exact ⟨⟨(e, a), he⟩, rfl⟩

/-- The second projection from the pullback of a path-connected covering map is a covering map.
An evenly covered neighborhood of `f a` pulls back to one of `a`, and its model fiber is
homeomorphic to the actual pullback fiber over `a`. -/
theorem pullbackSnd_isCoveringMap {p : E → B} (hp : IsPathConnectedCoveringMap p)
    (f : C(A, B)) : IsCoveringMap (Function.Pullback.snd (f := p) (g := (f : A → B))) := by
  change IsCoveringMap (fun x : Function.Pullback p f ↦ x.1.2)
  intro a
  rcases hp.2 (f a) with ⟨_hdisc, V, haV, hV, _hVPath, _hpV, H, hH⟩
  let toFiber :
      ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' ({a} : Set A)) →
        (p ⁻¹' ({f a} : Set B)) :=
    fun x ↦
      let hxa : x.1.1.2 = a := Set.mem_singleton_iff.mp x.2
      ⟨x.1.1.1, by simpa [hxa] using x.1.2⟩
  let fromFiberBase : (p ⁻¹' ({f a} : Set B)) → Function.Pullback p f :=
    fun y ↦
      let hy : p y.1 = f a := Set.mem_singleton_iff.mp y.2
      ⟨(y.1, a), hy⟩
  have hFromFiberMem :
      ∀ y : p ⁻¹' ({f a} : Set B),
        fromFiberBase y ∈ (fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' ({a} : Set A) := by
    intro y
    simp [fromFiberBase]
  let fromFiber :
      (p ⁻¹' ({f a} : Set B)) →
        ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' ({a} : Set A)) :=
    fun y ↦ ⟨fromFiberBase y, hFromFiberMem y⟩
  have hLeftFiber : Function.LeftInverse fromFiber toFiber := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    have hxa : x.1.1.2 = a := Set.mem_singleton_iff.mp x.2
    ext <;> simp [toFiber, fromFiber, fromFiberBase, hxa]
  have hRightFiber : Function.RightInverse fromFiber toFiber := by
    intro y
    apply Subtype.ext
    simp [toFiber, fromFiber, fromFiberBase]
  let hFiber :
      ((fun x : Function.Pullback p f ↦ x.1.2) ⁻¹' ({a} : Set A)) ≃ₜ
        (p ⁻¹' ({f a} : Set B)) :=
    { toFun := toFiber
      invFun := fromFiber
      left_inv := hLeftFiber
      right_inv := hRightFiber
      continuous_toFun := by
        dsimp [toFiber]
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ hFromFiberMem
        dsimp [fromFiberBase]
        fun_prop }
  exact (Function.Pullback.snd_isEvenlyCovered (f := f) (a := a) (I := p ⁻¹' ({f a} : Set B))
      haV hV H hH).of_fiber_homeomorph
    hFiber.symm

/-- Over a locally path-connected base, the second projection from the pullback of a
path-connected covering map is surjective and has path-connected evenly covered neighborhoods. -/
theorem pullbackSnd [LocallyPathConnectedSpace A]
    {p : E → B} (hp : IsPathConnectedCoveringMap p) (f : C(A, B)) :
    IsPathConnectedCoveringMap (Function.Pullback.snd (f := p) (g := (f : A → B))) :=
  (pullbackSnd_isCoveringMap hp f).isPathConnectedCoveringMap (pullbackSnd_surjective hp f)

/-- On a connected, locally path-connected base `A`, the projection from any connected
component of the pullback of a path-connected covering map `p` along `f` is again a
path-connected covering map. The restriction retains the sheets in the chosen component. -/
theorem pullbackComponent [ConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → B} (hp : IsPathConnectedCoveringMap p) (f : C(A, B))
    (D : ConnectedComponents (Function.Pullback p f)) :
    IsPathConnectedCoveringMap (Function.Pullback.componentSnd p f D) :=
  (hp.pullbackSnd f).restrictConnectedComponent D

/-- If `A` is connected and locally path connected, the second projection from any
connected component of the pullback of a path-connected covering map is a covering map. -/
theorem pullbackComponent_isCoveringMap [ConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → B} (hp : IsPathConnectedCoveringMap p) (f : C(A, B))
    (D : ConnectedComponents (Function.Pullback p f)) :
    IsCoveringMap (Function.Pullback.componentSnd p f D) :=
  (hp.pullbackComponent f D).isCoveringMap

end IsPathConnectedCoveringMap
