/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

open Path.Homotopic.Quotient
open CategoryTheory FundamentalGroup
open scoped FundamentalGroup Pointwise

universe u v w

variable {X : Type u} [TopologicalSpace X] {x y : X}
variable {Y : Type v} [TopologicalSpace Y]
variable {Z : Type w} [TopologicalSpace Z]

/-- The fundamental group of the real line based at zero is a subsingleton. -/
theorem fundamentalGroupRealZeroSubsingleton :
    Subsingleton (FundamentalGroup ℝ 0) := by
  infer_instance

/-- Every element of the fundamental group of the real line based at zero is the identity. -/
theorem fundamentalGroupRealZeroEqOne (γ : FundamentalGroup ℝ 0) :
    γ = 1 :=
  fundamentalGroupRealZeroSubsingleton.elim γ 1

/-- The canonical basepoint-change equivalence sends a loop class to its conjugate by the given
path. -/
theorem fundamentalGroupMulEquivOfPath_apply_fromPath (a : Path x y) (f : Path x x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.fromPath ⟦f⟧) =
      FundamentalGroup.fromPath ⟦(a.symm.trans f).trans a⟧ := by
  change mk (a.symm.trans (f.trans a)) = mk ((a.symm.trans f).trans a)
  rw [eq]
  exact (Path.Homotopic.trans_assoc a.symm f a).symm

/-- Homotopic paths with the same endpoints induce the same basepoint-change equivalence
on fundamental groups. -/
lemma fundamentalGroupMulEquivOfPath_homotopic_eq {a b : Path x y} (h : a.Homotopic b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a =
      FundamentalGroup.fundamentalGroupMulEquivOfPath b := by
  simpa [fundamentalGroupMulEquivOfPath] using
    congrArg (fun q ↦ ((Groupoid.isoEquivHom ..).symm q).conj) (eq.2 h)

/-- The basepoint-change equivalence induced by a path preserves multiplication. -/
theorem fundamentalGroupMulEquivOfPath_map_mul
    (a : Path x y) (g h : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a (g * h) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath a g *
        FundamentalGroup.fundamentalGroupMulEquivOfPath a h := by
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath a).map_mul g h

private lemma path_symm_iso_eq_inverse {a : Path x y} :
    ((Groupoid.isoEquivHom
      (FundamentalGroupoid.mk x)
      (FundamentalGroupoid.mk y)).symm ⟦a⟧).symm =
      (Groupoid.isoEquivHom
        (FundamentalGroupoid.mk y)
        (FundamentalGroupoid.mk x)).symm ⟦a.symm⟧ := by
  ext
  rfl

/-- The inverse of the basepoint-change equivalence induced by a path is induced by its reversal. -/
theorem fundamentalGroupMulEquivOfPath_symm (a : Path x y) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath a).symm =
      FundamentalGroup.fundamentalGroupMulEquivOfPath a.symm := by
  have conj_symm {C : Type _} [Category C] {A B : C} (α : A ≅ B) :
      α.conj.symm = α.symm.conj := by
    ext f
    apply α.conj.injective
    simp
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath,
    FundamentalGroup.fundamentalGroupMulEquivOfPath]
  ext f
  rw [conj_symm]
  simpa only [Equiv.symm_apply_eq] using
    congrArg (fun q ↦ q f) (congrArg Iso.conj (path_symm_iso_eq_inverse (a := a)))

/-- The identity continuous map induces the identity homomorphism on the
fundamental group at every basepoint. -/
theorem fundamentalGroupMap_id (x : X) :
    FundamentalGroup.map (.id X) x = MonoidHom.id (FundamentalGroup X x) := by
  ext γ
  refine Quotient.inductionOn γ ?_
  intro p
  rfl

/-- Composition of continuous maps induces the composition of the corresponding
homomorphisms on fundamental groups. -/
theorem fundamentalGroupMap_comp (p : C(X, Y)) (q : C(Y, Z)) (x : X) :
    FundamentalGroup.map (q.comp p) x =
      (FundamentalGroup.map q (p x)).comp (FundamentalGroup.map p x) := by
  ext γ
  refine Quotient.inductionOn γ ?_
  intro r
  rfl

namespace FundamentalGroup

/-- The maps induced by a continuous map `f` commute with basepoint change along a path
`δ` and along its image, transported to the target endpoints specified by `hx` and `hx'`. -/
theorem mapOfEq_comp_basepointChange (f : C(X, Y)) {x x' : X} {y y' : Y}
    (hx : f x = y) (hx' : f x' = y') (δ : Path x x') :
    (mapOfEq f hx').comp (fundamentalGroupMulEquivOfPath δ).toMonoidHom =
      (fundamentalGroupMulEquivOfPath ((δ.map f.continuous).cast hx.symm hx'.symm)).toMonoidHom.comp
        (mapOfEq f hx) := by
  let F := FundamentalGroupoid.map f
  let pathIso : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk x' :=
    (Groupoid.isoEquivHom _ _).symm ⟦δ⟧
  let startIso : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk y :=
    eqToIso (congrArg FundamentalGroupoid.mk hx)
  let endIso : FundamentalGroupoid.mk (f x') ≅ FundamentalGroupoid.mk y' :=
    eqToIso (congrArg FundamentalGroupoid.mk hx')
  let mappedIso : FundamentalGroupoid.mk y ≅ FundamentalGroupoid.mk y' :=
    (Groupoid.isoEquivHom _ _).symm ⟦(δ.map f.continuous).cast hx.symm hx'.symm⟧
  have hMapped : mappedIso = startIso.symm ≪≫ F.mapIso pathIso ≪≫ endIso := by
    ext
    simpa [mappedIso, startIso, pathIso, endIso, F, mk_map] using!
      (FundamentalGroupoid.conj_eqToHom (p := ⟦δ.map f.continuous⟧) hx.symm hx'.symm).symm
  ext α
  change endIso.conj (F.map (pathIso.conj α)) = mappedIso.conj (startIso.conj (F.map α))
  simp only [F.map_conj, hMapped, Iso.trans_conj, Iso.symm_self_conj]
  rfl

/-- If the endpoints of `δ` both map to `b` under `f`, the range of the map on fundamental
groups at the second endpoint is the conjugate of the range at the first endpoint by the class
of the projected loop at `b`. -/
theorem mapOfEq_range_eq_conj_of_path (f : C(X, Y)) {x x' : X} {b : Y}
    (hx : f x = b) (hx' : f x' = b) (δ : Path x x') :
    (mapOfEq f hx').range =
      MulAut.conj (fromPath ⟦(δ.map f.continuous).cast hx.symm hx'.symm⟧) •
        (mapOfEq f hx).range := by
  let g := fromPath ⟦(δ.map f.continuous).cast hx.symm hx'.symm⟧
  let c := (fundamentalGroupMulEquivOfPath δ).toMonoidHom
  have hcomp : (mapOfEq f hx').comp c = (MulAut.conj g).toMonoidHom.comp (mapOfEq f hx) :=
    mapOfEq_comp_basepointChange f hx hx' δ
  have hrange : ((mapOfEq f hx').comp c).range = (mapOfEq f hx').range := by
    rw [MonoidHom.range_comp,
      MonoidHom.range_eq_top_of_surjective c (fundamentalGroupMulEquivOfPath δ).surjective,
      ← MonoidHom.range_eq_map]
  rw [← hrange, hcomp, MonoidHom.range_comp, Subgroup.pointwise_smul_def]
  rfl

end FundamentalGroup

namespace IsCoveringMap

/-- A covering map induces an injective homomorphism on fundamental groups at every basepoint. -/
theorem fundamentalGroup_map_injective {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) := by
  intro γ₁ γ₂ h
  apply hp.injective_path_homotopic_map e e
  exact h

/-- If two points in the fiber `p ⁻¹' {b}` of a covering map are joined by a path in `E`,
the image subgroups of the induced maps on fundamental groups are conjugate inside `π₁(B, b)`.
The projected loop at `b` gives the conjugating element by naturality of basepoint change. -/
theorem fundamentalGroup_mapOfEq_range_conjugate_of_joined {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) {b : B} (e e' : p ⁻¹' {b}) (h : Joined e.1 e'.1) :
    ∃ g : FundamentalGroup B b,
      (mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
        MulAut.conj g • (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  let δ := h.somePath
  exact ⟨fromPath ⟦(δ.map hp.continuous).cast e.property.symm e'.property.symm⟧,
    mapOfEq_range_eq_conj_of_path ⟨p, hp.continuous⟩ e.property e'.property δ⟩

/-- If the total space `E` of a covering map `p : E → B` is path connected, then for any two
points `e` and `e'` in the same fiber over `b`, the image subgroups of the induced maps on
fundamental groups at `e` and `e'` are conjugate inside `π₁(B, b)`. -/
theorem fundamentalGroup_mapOfEq_range_conjugate_of_pathConnectedSpace {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} [PathConnectedSpace E]
    (hp : IsCoveringMap p) {b : B} (e e' : p ⁻¹' {b}) :
    ∃ g : FundamentalGroup B b,
      (mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
        MulAut.conj g • (mapOfEq ⟨p, hp.continuous⟩ e.property).range :=
  fundamentalGroup_mapOfEq_range_conjugate_of_joined hp e e' (PathConnectedSpace.joined e.1 e'.1)

end IsCoveringMap

namespace SimplyConnectedSpace

/-- A topological space is simply connected exactly when it is path connected and
its fundamental group is a subsingleton at every basepoint. -/
theorem iff_pathConnected_subsingleton :
    SimplyConnectedSpace X ↔
      PathConnectedSpace X ∧ ∀ x : X, Subsingleton (FundamentalGroup X x) := by
  constructor
  · intro hX
    let _ : SimplyConnectedSpace X := hX
    refine ⟨inferInstance, fun x ↦ ?_⟩
    change Subsingleton (Path.Homotopic.Quotient x x)
    infer_instance
  · intro hX
    rcases hX with ⟨hPath, hπ₁⟩
    let _ : PathConnectedSpace X := hPath
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨hPath, fun x γ ↦ ?_⟩
    have hsub := hπ₁ x
    change Subsingleton (Path.Homotopic.Quotient x x) at hsub
    exact Quotient.exact (@Subsingleton.elim (Path.Homotopic.Quotient x x) hsub ⟦γ⟧ ⟦Path.refl x⟧)

end SimplyConnectedSpace
