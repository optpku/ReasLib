/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.GroupTheory.EckmannHilton
public import Mathlib.Topology.Category.TopCat.Opens
import ReasLib.Topology.Homotopy.Relative
public import ReasLib.CategoryTheory.Conj

/-!
# Fundamental groups

Basepoint change along a path acts on loop classes by conjugation and respects path
concatenation and reversal. When the fundamental group is abelian, this equivalence
is independent of the chosen path between the basepoints.

Continuous maps induce homomorphisms compatible with basepoint change. A homotopy
relates the homomorphisms at its ends by transport along the path traced by the
basepoint. Homotopy equivalences induce group isomorphisms, and the fundamental group
of a product is the product of the fundamental groups. The file also gives triviality
results for contractible spaces and retracts with trivial ambient fundamental group.

Covering maps induce injective homomorphisms. Lifting loops realizes conjugates of
the image subgroup at points in the same fiber. At the unit of an H-space, pointwise
multiplication and concatenation of loop classes agree by the Eckmann–Hilton argument,
so the fundamental group there is abelian.
-/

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
  apply End.ext
  change mk (a.symm.trans (f.trans a)) = mk ((a.symm.trans f).trans a)
  exact eq.mpr (Path.Homotopic.trans_assoc a.symm f a).symm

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

/-- Basepoint change along the concatenation of two composable paths is the composition
of the basepoint-change equivalences along the first and then the second path. -/
theorem fundamentalGroupMulEquivOfPath_trans {z : X} (a : Path x y) (b : Path y z) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (a.trans b) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath a).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath b) := by
  let α : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom _ _).symm ⟦a⟧
  let β : FundamentalGroupoid.mk y ≅ FundamentalGroupoid.mk z :=
    (Groupoid.isoEquivHom _ _).symm ⟦b⟧
  have hcomp : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
      (FundamentalGroupoid.mk z)).symm ⟦a.trans b⟧ = α ≪≫ β := by
    ext
    rfl
  apply MulEquiv.ext
  intro f
  change ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk z)).symm ⟦a.trans b⟧).conj f = β.conj (α.conj f)
  rw [hcomp]
  exact Iso.trans_conj α β f

/-- Inserting the loop `a.trans b.symm` before `b` gives a path homotopic to `a`
relative to the endpoints. -/
private lemma trans_symm_cancel_homotopic (a b : Path x y) :
    ((a.trans b.symm).trans b).Homotopic a := by
  -- Reassociate the concatenation so that `b.symm.trans b` cancels to the constant path.
  refine (Path.Homotopic.trans_assoc a b.symm b).trans ?_
  -- Replace the middle loop by the constant path and then remove the trailing constant segment.
  refine (Path.Homotopic.hcomp (Path.Homotopic.refl a) (Path.Homotopic.symm_trans b)).trans ?_
  exact Path.Homotopic.trans_refl a

/-- Basepoint change along any loop at `x` is the identity automorphism when the
fundamental group at `x` is abelian. -/
theorem fundamentalGroupMulEquivOfLoop_eq_one_of_commutative
    [Std.Commutative ((· * ·) : FundamentalGroup X x → FundamentalGroup X x → FundamentalGroup X x)]
    (ℓ : Path x x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ℓ =
      (1 : FundamentalGroup X x ≃* FundamentalGroup X x) := by
  let α : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk x :=
    (Groupoid.isoEquivHom _ _).symm ⟦ℓ⟧
  -- Unfold the loop action to conjugation by the corresponding groupoid isomorphism.
  apply MulEquiv.ext
  intro g
  change α.conj g = g
  exact α.conj_apply_eq_self_of_commutative g

/-- If the fundamental group at `x` is abelian, the basepoint-change equivalence
from the fundamental group at `x` to the one at `y` is independent of the chosen
path class from `x` to `y`. -/
theorem fundamentalGroupMulEquivOfPath_eq_of_abelian
    [Std.Commutative ((· * ·) : FundamentalGroup X x → FundamentalGroup X x → FundamentalGroup X x)]
    (a b : Path x y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a =
      FundamentalGroup.fundamentalGroupMulEquivOfPath b := by
  let loop := a.trans b.symm
  have hloop : FundamentalGroup.fundamentalGroupMulEquivOfPath loop =
      (1 : FundamentalGroup X x ≃* FundamentalGroup X x) :=
    fundamentalGroupMulEquivOfLoop_eq_one_of_commutative loop
  have hpath : (loop.trans b).Homotopic a :=
    trans_symm_cancel_homotopic a b
  -- Compare `a` with `b` through the loop `a.trans b.symm` based at `x`.
  calc
    FundamentalGroup.fundamentalGroupMulEquivOfPath a =
        FundamentalGroup.fundamentalGroupMulEquivOfPath (loop.trans b) :=
      (fundamentalGroupMulEquivOfPath_homotopic_eq hpath).symm
    -- Split basepoint change along the composite into the loop action followed by transport along `b`.
    _ = (FundamentalGroup.fundamentalGroupMulEquivOfPath loop).trans
          (FundamentalGroup.fundamentalGroupMulEquivOfPath b) :=
      fundamentalGroupMulEquivOfPath_trans loop b
    -- The loop action is trivial in an abelian fundamental group.
    _ = FundamentalGroup.fundamentalGroupMulEquivOfPath b := by
      rw [hloop]
      ext g
      rfl

/-- If the fundamental group at `x` is abelian, the basepoint-change equivalence
from `x` to `y` along the path selected by `h : Joined x y` agrees with the
equivalence induced by any path `a` from `x` to `y`. -/
theorem FundamentalGroup.mulEquivOfJoined_eq_of_path
    [Std.Commutative ((· * ·) : FundamentalGroup X x → FundamentalGroup X x → FundamentalGroup X x)]
    (h : Joined x y) (a : Path x y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath h.somePath =
      FundamentalGroup.fundamentalGroupMulEquivOfPath a :=
  _root_.fundamentalGroupMulEquivOfPath_eq_of_abelian h.somePath a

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
    apply MulEquiv.ext
    intro f
    apply α.conj.injective
    exact (α.conj.apply_symm_apply f).trans (α.self_symm_conj f).symm
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath,
    FundamentalGroup.fundamentalGroupMulEquivOfPath, conj_symm]
  exact congrArg Iso.conj (path_symm_iso_eq_inverse (a := a))

/-- The identity continuous map induces the identity homomorphism on the
fundamental group at every basepoint. -/
theorem fundamentalGroupMap_id (x : X) :
    FundamentalGroup.map (.id X) x = MonoidHom.id (FundamentalGroup X x) := by
  apply MonoidHom.ext
  rintro ⟨⟨p⟩⟩
  rfl

/-- Composition of continuous maps induces the composition of the corresponding
homomorphisms on fundamental groups. -/
theorem fundamentalGroupMap_comp (p : C(X, Y)) (q : C(Y, Z)) (x : X) :
    FundamentalGroup.map (q.comp p) x =
      (FundamentalGroup.map q (p x)).comp (FundamentalGroup.map p x) := by
  apply MonoidHom.ext
  rintro ⟨⟨r⟩⟩
  rfl

namespace FundamentalGroup

open scoped ContinuousMap FundamentalGroupoid

/-- The fundamental group of a contractible space is trivial at every basepoint. -/
theorem subsingleton_of_contractible [ContractibleSpace X] (x : X) :
    Subsingleton (FundamentalGroup X x) := by
  infer_instance

/-- The inclusion of a contractible open subset sends each element of its fundamental group
to the identity in the ambient fundamental group. -/
theorem _root_.fundamentalGroup_map_from_contractible_open_eq_one
    {X : Type u} [TopologicalSpace X]
    (V : TopologicalSpace.Opens (TopCat.of X))
    [ContractibleSpace V]
    (x : V)
    (γ : FundamentalGroup V x) :
    FundamentalGroup.map (TopologicalSpace.Opens.inclusion' V).hom x γ = 1 := by
  have hγ : γ = 1 := (FundamentalGroup.subsingleton_of_contractible x).elim _ _
  rw [hγ]
  exact map_one _

/-- The multiplicative equivalence between the fundamental groups at corresponding
basepoints induced by an unbased homotopy equivalence. -/
noncomputable def mulEquivOfHomotopyEquiv
    (e : X ≃ₕ Y)
    (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  let F := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor
  let hF : F.FullyFaithful := .ofFullyFaithful F
  hF.mulEquivEnd (FundamentalGroupoid.mk x)

/-- The underlying homomorphism of the homotopy-equivalence-induced fundamental-group
equivalence is the homomorphism induced by the forward continuous map. -/
@[simp] theorem mulEquivOfHomotopyEquiv_toMonoidHom
    (e : X ≃ₕ Y)
    (x : X) :
    (mulEquivOfHomotopyEquiv e x).toMonoidHom = FundamentalGroup.map e.toFun x :=
  rfl

/-- The projections from a product space induce a multiplicative equivalence from the
fundamental group at `(x, y)` to the product of the fundamental groups at `x` and `y`.
Its inverse pairs loop classes. -/
noncomputable def mulEquivProd (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* (FundamentalGroup X x × FundamentalGroup Y y) :=
  let projections := MonoidHom.prod (FundamentalGroup.map ContinuousMap.fst (x, y))
    (FundamentalGroup.map ContinuousMap.snd (x, y))
  { toFun := projections
    invFun := fun p ↦ fromPath (Path.Homotopic.prod p.1.toPath p.2.toPath)
    left_inv := fun p ↦ End.ext (Path.Homotopic.prod_projLeft_projRight p.toPath)
    right_inv := fun p ↦ Prod.ext
      (End.ext (Path.Homotopic.projLeft_prod p.1.toPath p.2.toPath))
      (End.ext (Path.Homotopic.projRight_prod p.1.toPath p.2.toPath))
    map_mul' := projections.map_mul }

/-- The forward homomorphism of the product equivalence is the pair of homomorphisms induced
by the two continuous projections at `(x, y)`. -/
@[simp] theorem mulEquivProd_toMonoidHom (x : X) (y : Y) :
    (mulEquivProd x y).toMonoidHom =
      MonoidHom.prod (FundamentalGroup.map ContinuousMap.fst (x, y))
        (FundamentalGroup.map ContinuousMap.snd (x, y)) :=
  rfl

/-- The homomorphism induced by the two projections from the fundamental group of a product
at `(x, y)` to the product of the fundamental groups is an isomorphism in `GrpCat`. -/
instance isIso_map_prod (x : X) (y : Y) :
    IsIso (GrpCat.ofHom
      (MonoidHom.prod (FundamentalGroup.map ContinuousMap.fst (x, y))
        (FundamentalGroup.map ContinuousMap.snd (x, y)))) := by
  let i : GrpCat.of (FundamentalGroup (X × Y) (x, y)) ≅
      GrpCat.of (FundamentalGroup X x × FundamentalGroup Y y) :=
    (mulEquivProd x y).toGrpIso
  rw [← mulEquivProd_toMonoidHom x y]
  exact i.isIso_hom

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
  apply MonoidHom.ext
  intro α
  change endIso.conj (F.mapEnd (FundamentalGroupoid.mk x') (pathIso.conj α)) =
    mappedIso.conj (startIso.conj (F.mapEnd (FundamentalGroupoid.mk x) α))
  have hF : F.mapEnd (FundamentalGroupoid.mk x') (pathIso.conj α) =
      (F.mapIso pathIso).conj (F.mapEnd (FundamentalGroupoid.mk x) α) :=
    End.ext (F.map_conj pathIso α)
  rw [hF, hMapped]
  let g := F.mapEnd (FundamentalGroupoid.mk x) α
  symm
  calc
    (startIso.symm ≪≫ F.mapIso pathIso ≪≫ endIso).conj (startIso.conj g) =
        (F.mapIso pathIso ≪≫ endIso).conj (startIso.symm.conj (startIso.conj g)) :=
      Iso.trans_conj startIso.symm (F.mapIso pathIso ≪≫ endIso) (startIso.conj g)
    _ = (F.mapIso pathIso ≪≫ endIso).conj g :=
      congrArg (fun a ↦ (F.mapIso pathIso ≪≫ endIso).conj a) (Iso.symm_self_conj startIso g)
    _ = endIso.conj ((F.mapIso pathIso).conj g) :=
      Iso.trans_conj (F.mapIso pathIso) endIso g

/-- For a homotopy `H` from `p` to `q`, the fundamental-group map induced by `p` at `x`
followed by basepoint change along `H.evalAt x` equals the map induced by `q` at `x`. -/
theorem basepointChange_comp_map_of_homotopy (p q : C(X, Y)) (H : p.Homotopy q) (x : X) :
    (fundamentalGroupMulEquivOfPath (H.evalAt x)).toMonoidHom.comp (FundamentalGroup.map p x) =
      FundamentalGroup.map q x := by
  let e : (FundamentalGroupoid.map p).obj ⟨x⟩ ≅ (FundamentalGroupoid.map q).obj ⟨x⟩ :=
    (Groupoid.isoEquivHom _ _).symm ⟦H.evalAt x⟧
  apply MonoidHom.ext
  intro α
  apply End.ext
  change e.inv ≫ ((FundamentalGroupoid.map p).map α.asHom ≫ e.hom) =
    (FundamentalGroupoid.map q).map α.asHom
  have hnat :
      (FundamentalGroupoid.map p).map α.asHom ≫ e.hom =
        e.hom ≫ (FundamentalGroupoid.map q).map α.asHom :=
    NatTrans.naturality (FundamentalGroupoidFunctor.homotopicMapsNatIso H) α.asHom
  exact ((e.eq_inv_comp).2 hnat.symm).symm

/-- Maps homotopic relative to a singleton induce the same fundamental-group homomorphism
after identifying their values at the fixed point with a common target basepoint. -/
theorem mapOfEq_eq_of_homotopyRel_singleton
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} {x : X} {y : Y}
    (H : f.HomotopyRel g ({x} : Set X)) (hf : f x = y) (hg : g x = y) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  -- First identify the track of the fixed point with the constant path at the chosen basepoint.
  have htrack : (H.evalAt x).cast hf.symm hg.symm = Path.refl y :=
    H.evalAt_singleton_cast_eq_refl hf hg
  let eP : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk (g x) :=
    (Groupoid.isoEquivHom _ _).symm ⟦H.evalAt x⟧
  let eHf : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk y :=
    eqToIso (congr_arg FundamentalGroupoid.mk hf)
  let eHg : FundamentalGroupoid.mk (g x) ≅ FundamentalGroupoid.mk y :=
    eqToIso (congr_arg FundamentalGroupoid.mk hg)
  -- The casted track is trivial, so composing the track with the endpoint identifications gives
  -- exactly the equality isomorphism from `f x` to `y`.
  have htrans_hom : eP.hom ≫ eHg.hom = eHf.hom := by
    have hcast_hom :
        eqToHom (congr_arg FundamentalGroupoid.mk hf.symm) ≫ eP.hom ≫ eHg.hom = 𝟙 _ := by
      have hcast := FundamentalGroupoid.conj_eqToHom
        (p := Path.Homotopic.Quotient.mk (H.evalAt x)) hf.symm hg.symm
      rw [← Path.Homotopic.Quotient.mk_cast, htrack] at hcast
      rw [FundamentalGroupoid.id_eq_path_refl]
      exact hcast
    simpa [eHf, Category.assoc] using
      congrArg (fun k ↦ eHf.hom ≫ k) hcast_hom
  have htrans_iso : eP ≪≫ eHg = eHf := by
    ext
    exact htrans_hom
  apply MonoidHom.ext
  intro α
  -- The homotopy track gives the basepoint-change relation before the endpoint transport.
  have hcomm : eP.conj (FundamentalGroup.map f x α) = FundamentalGroup.map g x α := by
    exact congrArg (fun k ↦ k α)
      (FundamentalGroup.basepointChange_comp_map_of_homotopy f g H.toHomotopy x)
  -- Transporting that relation to the common basepoint turns it into equality of `mapOfEq`.
  have hconj :
      eHg.conj (eP.conj (FundamentalGroup.map f x α)) =
        eHf.conj (FundamentalGroup.map f x α) := by
    simpa [htrans_iso] using
      (eP.trans_conj eHg (FundamentalGroup.map f x α)).symm
  change eHf.conj (FundamentalGroup.map f x α) = eHg.conj (FundamentalGroup.map g x α)
  rw [← hconj, hcomm]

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
  apply End.ext
  exact hp.injective_path_homotopic_map e e
    (congrArg (fun γ : FundamentalGroup B (p e) ↦ γ.toPath) h)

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

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- Lifting a loop at `b` along a covering map from a point in the fiber over `b` ends in
the same fiber. -/
theorem liftPath_endpoint_mem_fiber (hp : IsCoveringMap p) {b : B} (e : p ⁻¹' {b})
    (γ : Path b b) :
    p (hp.liftPath γ e.1 (γ.source.trans e.2.symm) 1) = b := by
  -- Project the lifted loop back to the base and evaluate at the endpoint.
  simpa using
    (congr_fun (hp.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) 1).trans γ.target

/-- The endpoint of the lifted loop, viewed as a point of the fiber over `b`. -/
private noncomputable abbrev lifted_loop_endpoint (hp : IsCoveringMap p) {b : B}
    (e : p ⁻¹' {b}) (γ : Path b b) : p ⁻¹' {b} :=
  ⟨hp.liftPath γ e.1 (γ.source.trans e.2.symm) 1, liftPath_endpoint_mem_fiber hp e γ⟩

/-- The lift of a loop at `b` as a path in the total space from `e` to its lifted endpoint. -/
private noncomputable abbrev lifted_loop_path (hp : IsCoveringMap p) {b : B}
    (e : p ⁻¹' {b}) (γ : Path b b) : Path e.1 (lifted_loop_endpoint hp e γ).1 :=
  Path.mk (hp.liftPath γ e.1 (γ.source.trans e.2.symm))
    (hp.liftPath_zero γ e.1 (γ.source.trans e.2.symm))
    rfl

/-- Projecting the lifted path and transporting its endpoints to `b` recovers the original loop. -/
private theorem liftPath_projection_eq_loop (hp : IsCoveringMap p) {b : B} (e : p ⁻¹' {b})
    (γ : Path b b) :
    ((lifted_loop_path hp e γ).map hp.continuous).cast e.property.symm
      (lifted_loop_endpoint hp e γ).property.symm = γ := by
  -- The lifted path was defined precisely so that its projection is `γ` pointwise.
  ext t
  simpa [lifted_loop_path] using
    congr_fun (hp.liftPath_lifts γ e.1 (γ.source.trans e.2.symm)) t

/-- The endpoint of the lift of `γ` from `e` has fundamental-group image equal to the
conjugate of the image at `e` by the class of `γ`. -/
private theorem exists_fiberPoint_mapOfEq_range_eq_conjugate_of_loop
    (hp : IsCoveringMap p) {b : B} (e : p ⁻¹' {b}) (γ : Path b b) :
    ∃ e' : p ⁻¹' {b},
      (mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
        MulAut.conj (fromPath ⟦γ⟧) • (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  refine ⟨lifted_loop_endpoint hp e γ, ?_⟩
  have hconj :=
    FundamentalGroup.mapOfEq_range_eq_conj_of_path ⟨p, hp.continuous⟩ e.property
      (lifted_loop_endpoint hp e γ).property
      (lifted_loop_path hp e γ)
  -- Replace the projected lifted loop by the original loop representative `γ`.
  rwa [liftPath_projection_eq_loop (hp := hp) e γ] at hconj

/-- For a covering map `p : E → B` and a point `e` of the fiber over `b`, every conjugate
of the image subgroup `p_*(π₁(E, e))` in `π₁(B, b)` is the image subgroup at some point of
the same fiber. -/
theorem exists_fiberPoint_mapOfEq_range_eq_conj (hp : IsCoveringMap p) {b : B}
    (e : p ⁻¹' {b}) (g : FundamentalGroup B b) :
    ∃ e' : p ⁻¹' {b},
      (mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
        MulAut.conj g • (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  -- Choose a loop representative of `g`, lift it from `e`, and apply the loop-level lemma.
  simpa using
    (Path.Homotopic.Quotient.ind
      (motive := fun q : Path.Homotopic.Quotient b b ↦
        ∃ e' : p ⁻¹' {b},
          (mapOfEq ⟨p, hp.continuous⟩ e'.property).range =
            MulAut.conj (fromPath q) • (mapOfEq ⟨p, hp.continuous⟩ e.property).range)
      (fun γ ↦ exists_fiberPoint_mapOfEq_range_eq_conjugate_of_loop (hp := hp) e γ)
      (FundamentalGroup.toPath g))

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
    exact ⟨inferInstance, fun x ↦ inferInstance⟩
  · intro hX
    rcases hX with ⟨hPath, hπ₁⟩
    let _ : PathConnectedSpace X := hPath
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨hPath, fun x γ ↦ ?_⟩
    apply eq.mp
    exact congrArg (fun p : FundamentalGroup X x ↦ p.toPath)
      ((hπ₁ x).elim (fromPath ⟦γ⟧) (fromPath ⟦Path.refl x⟧))

end SimplyConnectedSpace

section ClosedBall

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed ball of nonnegative radius in a real normed space is contractible,
hence simply connected. -/
theorem simplyConnectedClosedBall (c : E) (r : ℝ) (hr : 0 ≤ r) :
    SimplyConnectedSpace (Metric.closedBall c r) :=
  @SimplyConnectedSpace.ofContractible (Metric.closedBall c r) _
    (Metric.contractibleSpace_closedBall hr)

/-- The fundamental group of a closed ball of nonnegative radius in a real normed
space is a subsingleton at every basepoint. Contractibility gives simple connectedness,
so the based loops all represent the same homotopy class. -/
theorem fundamentalGroupClosedBallSubsingleton (c : E) (r : ℝ) (hr : 0 ≤ r)
    (b : Metric.closedBall c r) : Subsingleton (FundamentalGroup (Metric.closedBall c r) b) :=
  (SimplyConnectedSpace.iff_pathConnected_subsingleton.mp
    (simplyConnectedClosedBall c r hr)).2 b

/-- At any basepoint of a closed ball of nonnegative radius in a real normed space,
every element of the fundamental group equals the identity because the group is a
subsingleton. -/
theorem fundamentalGroupClosedBallEqOne (c : E) (r : ℝ) (hr : 0 ≤ r)
    (b : Metric.closedBall c r) (γ : FundamentalGroup (Metric.closedBall c r) b) : γ = 1 :=
  (fundamentalGroupClosedBallSubsingleton c r hr b).elim γ 1

end ClosedBall

noncomputable section

open scoped unitInterval

section HSpace

variable {X : Type u} [TopologicalSpace X] [HSpace X]

/-- Pointwise multiplication of based-loop homotopy classes induced by the ambient
`HSpace` multiplication, with both endpoints transported back to its unit. -/
def loop_hmul_class
    (p q : Path.Homotopic.Quotient (HSpace.e : X) HSpace.e) :
    Path.Homotopic.Quotient (HSpace.e : X) HSpace.e :=
  ((Path.Homotopic.prod p q).map HSpace.hmul).cast
    HSpace.hmul_e_e.symm
    HSpace.hmul_e_e.symm

/-- The left-unit homotopy of an `HSpace` gives a based homotopy from the pointwise
product of the constant loop and a loop to that loop. -/
private lemma loop_hmul_refl_left_homotopic (γ : Path (HSpace.e : X) HSpace.e) :
    ((((Path.refl HSpace.e).prod γ).map HSpace.hmul.continuous).cast
      HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).Homotopic γ := by
  -- Track the homotopy `(t, s) ↦ e ⋀ γ s` directly on the square.
  refine ⟨{
    toFun := fun p => HSpace.eHmul (p.1, γ p.2)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro s
      simp [Path.cast]
    map_one_left := by
      intro s
      simp
    prop' := by
      intro t s hs
      rcases hs with rfl | rfl
      · calc
          ({ toFun := fun x ↦ HSpace.eHmul ((t, x).1, γ (t, x).2), continuous_toFun := by
                fun_prop } : C(I, X)) 0 = HSpace.eHmul (t, (HSpace.e : X)) := by
              simp
          _ = HSpace.e := by
            calc
              HSpace.eHmul (t, (HSpace.e : X)) = HSpace.hmul (HSpace.e, HSpace.e) := by
                exact HSpace.eHmul.2 t (HSpace.e : X) (by simp)
              _ = HSpace.e := HSpace.hmul_e_e
          _ = ((((Path.refl HSpace.e).prod γ).map HSpace.hmul.continuous).cast
                HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).toContinuousMap 0 := by
              simp [Path.cast, HSpace.hmul_e_e]
      · calc
          ({ toFun := fun x ↦ HSpace.eHmul ((t, x).1, γ (t, x).2), continuous_toFun := by
                fun_prop } : C(I, X)) 1 = HSpace.eHmul (t, (HSpace.e : X)) := by
              simp
          _ = HSpace.e := by
            calc
              HSpace.eHmul (t, (HSpace.e : X)) = HSpace.hmul (HSpace.e, HSpace.e) := by
                exact HSpace.eHmul.2 t (HSpace.e : X) (by simp)
              _ = HSpace.e := HSpace.hmul_e_e
          _ = ((((Path.refl HSpace.e).prod γ).map HSpace.hmul.continuous).cast
                HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).toContinuousMap 1 := by
              simp [Path.cast, HSpace.hmul_e_e] }⟩

/-- The right-unit homotopy of an `HSpace` gives a based homotopy from the pointwise
product of a loop and the constant loop to that loop. -/
private lemma loop_hmul_refl_right_homotopic (γ : Path (HSpace.e : X) HSpace.e) :
    (((γ.prod (Path.refl HSpace.e)).map HSpace.hmul.continuous).cast
      HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).Homotopic γ := by
  -- Track the homotopy `(t, s) ↦ γ s ⋀ e` directly on the square.
  refine ⟨{
    toFun := fun p => HSpace.hmulE (p.1, γ p.2)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro s
      simp [Path.cast]
    map_one_left := by
      intro s
      simp
    prop' := by
      intro t s hs
      rcases hs with rfl | rfl
      · calc
          ({ toFun := fun x ↦ HSpace.hmulE ((t, x).1, γ (t, x).2), continuous_toFun := by
                fun_prop } : C(I, X)) 0 = HSpace.hmulE (t, (HSpace.e : X)) := by
              simp
          _ = HSpace.e := by
            calc
              HSpace.hmulE (t, (HSpace.e : X)) = HSpace.hmul (HSpace.e, HSpace.e) := by
                exact HSpace.hmulE.2 t (HSpace.e : X) (by simp)
              _ = HSpace.e := HSpace.hmul_e_e
          _ = (((γ.prod (Path.refl HSpace.e)).map HSpace.hmul.continuous).cast
                HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).toContinuousMap 0 := by
              simp [Path.cast, HSpace.hmul_e_e]
      · calc
          ({ toFun := fun x ↦ HSpace.hmulE ((t, x).1, γ (t, x).2), continuous_toFun := by
                fun_prop } : C(I, X)) 1 = HSpace.hmulE (t, (HSpace.e : X)) := by
              simp
          _ = HSpace.e := by
            calc
              HSpace.hmulE (t, (HSpace.e : X)) = HSpace.hmul (HSpace.e, HSpace.e) := by
                exact HSpace.hmulE.2 t (HSpace.e : X) (by simp)
              _ = HSpace.e := HSpace.hmul_e_e
          _ = (((γ.prod (Path.refl HSpace.e)).map HSpace.hmul.continuous).cast
                HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).toContinuousMap 1 := by
              simp [Path.cast, HSpace.hmul_e_e] }⟩

end HSpace

section

variable {X : Type u} [TopologicalSpace X]

/-- Composition of path homotopy classes commutes with transport of their endpoints. -/
private lemma loop_class_cast_trans {a₂ b₂ c₂ a₁ b₁ c₁ : X}
    (p : Path.Homotopic.Quotient a₂ b₂) (q : Path.Homotopic.Quotient b₂ c₂)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    (p.cast ha hb).trans (q.cast hb hc) = (p.trans q).cast ha hc := by
  induction p using Quotient.ind
  rename_i p
  induction q using Quotient.ind
  rename_i q
  rfl

end

section HSpace

variable {X : Type u} [TopologicalSpace X] [HSpace X]

/-- The constant loop is a left unit for pointwise multiplication of based-loop
homotopy classes in an `HSpace`. -/
lemma loop_hmul_class_refl_left (q : Path.Homotopic.Quotient (HSpace.e : X) HSpace.e) :
    loop_hmul_class (X := X) (Path.Homotopic.Quotient.refl HSpace.e) q = q := by
  induction q using Quotient.ind
  rename_i γ
  -- Reduce to the explicit left-unit homotopy on representatives.
  change Path.Homotopic.Quotient.mk
      ((((Path.refl HSpace.e).prod γ).map HSpace.hmul.continuous).cast
        HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm) = Path.Homotopic.Quotient.mk γ
  rw [Path.Homotopic.Quotient.eq]
  exact loop_hmul_refl_left_homotopic (X := X) γ

/-- The constant loop is a right unit for pointwise multiplication of based-loop
homotopy classes in an `HSpace`. -/
lemma loop_hmul_class_refl_right (q : Path.Homotopic.Quotient (HSpace.e : X) HSpace.e) :
    loop_hmul_class (X := X) q (Path.Homotopic.Quotient.refl HSpace.e) = q := by
  induction q using Quotient.ind
  rename_i γ
  -- Reduce to the explicit right-unit homotopy on representatives.
  change Path.Homotopic.Quotient.mk
      (((γ.prod (Path.refl HSpace.e)).map HSpace.hmul.continuous).cast
        HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm) = Path.Homotopic.Quotient.mk γ
  rw [Path.Homotopic.Quotient.eq]
  exact loop_hmul_refl_right_homotopic (X := X) γ

/-- Pointwise multiplication of based-loop homotopy classes in an `HSpace` satisfies
the interchange law with path composition. -/
lemma loop_hmul_class_interchange
    (p₁ q₁ p₂ q₂ : Path.Homotopic.Quotient (HSpace.e : X) HSpace.e) :
    (loop_hmul_class (X := X) p₁ q₁).trans (loop_hmul_class (X := X) p₂ q₂) =
      loop_hmul_class (X := X) (p₁.trans p₂) (q₁.trans q₂) := by
  induction p₁, q₁ using Path.Homotopic.Quotient.ind₂
  rename_i a c
  induction p₂, q₂ using Path.Homotopic.Quotient.ind₂
  rename_i b d
  -- On representatives this is the interchange between product paths and composition.
  change Path.Homotopic.Quotient.mk
      ((((a.prod c).map HSpace.hmul.continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).trans
        (((b.prod d).map HSpace.hmul.continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm)) =
    Path.Homotopic.Quotient.mk
      ((((a.trans b).prod (c.trans d)).map HSpace.hmul.continuous).cast
        HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm)
  congr 1
  calc
    ((((a.prod c).map HSpace.hmul.continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm).trans
        (((b.prod d).map HSpace.hmul.continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm)) =
        ((((a.prod c).map HSpace.hmul.continuous).trans ((b.prod d).map HSpace.hmul.continuous)).cast
          HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm) := by
            simpa using (Path.cast_trans
              ((a.prod c).map HSpace.hmul.continuous)
              ((b.prod d).map HSpace.hmul.continuous)
              HSpace.hmul_e_e.symm
              HSpace.hmul_e_e.symm
              HSpace.hmul_e_e.symm).symm
    _ = ((((a.prod c).trans (b.prod d)).map HSpace.hmul.continuous).cast
          HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm) := by
            rw [← Path.map_trans]
    _ = ((((a.trans b).prod (c.trans d)).map HSpace.hmul.continuous).cast
          HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm) := by
            simp [Path.trans_prod_eq_prod_trans]

/-- Pointwise multiplication of based-loop homotopy classes in an `HSpace` agrees
with path composition. -/
lemma loop_hmul_class_eq_trans
    (p q : Path.Homotopic.Quotient (HSpace.e : X) HSpace.e) :
    loop_hmul_class (X := X) p q = p.trans q := by
  let htrans :
      EckmannHilton.IsUnital
        (Path.Homotopic.Quotient.trans :
          Path.Homotopic.Quotient (HSpace.e : X) HSpace.e →
            Path.Homotopic.Quotient (HSpace.e : X) HSpace.e →
              Path.Homotopic.Quotient (HSpace.e : X) HSpace.e)
        (Path.Homotopic.Quotient.refl HSpace.e) :=
    { left_id := Path.Homotopic.Quotient.refl_trans
      right_id := Path.Homotopic.Quotient.trans_refl }
  let hhmul :
      EckmannHilton.IsUnital (loop_hmul_class (X := X)) (Path.Homotopic.Quotient.refl HSpace.e) :=
    { left_id := loop_hmul_class_refl_left (X := X)
      right_id := loop_hmul_class_refl_right (X := X) }
  -- Apply the abstract Eckmann-Hilton argument to the two loop operations.
  exact
    (congr_fun₂ (EckmannHilton.mul htrans hhmul (loop_hmul_class_interchange (X := X))) p q).symm

/-- Path composition is commutative on based-loop homotopy classes at the unit of
an `HSpace`. -/
private lemma loop_trans_comm
    (p q : Path.Homotopic.Quotient (HSpace.e : X) HSpace.e) :
    p.trans q = q.trans p := by
  let htrans :
      EckmannHilton.IsUnital
        (Path.Homotopic.Quotient.trans :
          Path.Homotopic.Quotient (HSpace.e : X) HSpace.e →
            Path.Homotopic.Quotient (HSpace.e : X) HSpace.e →
              Path.Homotopic.Quotient (HSpace.e : X) HSpace.e)
        (Path.Homotopic.Quotient.refl HSpace.e) :=
    { left_id := Path.Homotopic.Quotient.refl_trans
      right_id := Path.Homotopic.Quotient.trans_refl }
  let hhmul :
      EckmannHilton.IsUnital (loop_hmul_class (X := X)) (Path.Homotopic.Quotient.refl HSpace.e) :=
    { left_id := loop_hmul_class_refl_left (X := X)
      right_id := loop_hmul_class_refl_right (X := X) }
  -- Compare path composition to the `HSpace` loop product, then use its commutativity.
  calc
    p.trans q = loop_hmul_class (X := X) p q := (loop_hmul_class_eq_trans (X := X) p q).symm
    _ = loop_hmul_class (X := X) q p :=
      (EckmannHilton.mul_comm htrans hhmul (loop_hmul_class_interchange (X := X))).comm p q
    _ = q.trans p := loop_hmul_class_eq_trans (X := X) q p

/-- Multiplication on the fundamental group at the unit of an `HSpace` is commutative. -/
-- Proof sketch: use the `HSpace` multiplication on loops based at `HSpace.e`, compare it with path
-- composition at the level of homotopy classes, and conclude by the Eckmann-Hilton argument.
theorem fundamentalGroup_mul_comm (a b : FundamentalGroup X HSpace.e) :
    a * b = b * a := by
  -- Translate the group law into path composition of loop classes and use commutativity there.
  apply End.ext
  exact loop_trans_comm (X := X) b.toPath a.toPath

/-- The fundamental group at the unit of an `HSpace` is abelian. In particular, the fundamental
group of a topological group at the identity is abelian via `IsTopologicalGroup.hSpace`. -/
instance fundamentalGroup_commGroup : CommGroup (FundamentalGroup X HSpace.e) :=
  { (inferInstance : Group (FundamentalGroup X HSpace.e)) with
      mul_comm := fundamentalGroup_mul_comm }

end HSpace

section ContinuousMul

variable {G : Type u} [TopologicalSpace G] [MulOneClass G] [ContinuousMul G]

/-- For loops based at the unit of a topological space with continuous unital
multiplication, pointwise multiplication is homotopic relative to endpoints to path
composition. In particular, this applies to topological groups. -/
-- Proof sketch: consider the square `(s, t) ↦ γ s * δ t`; its diagonal recovers the identity-loop
-- specialization of `Path.mul`, while its boundary yields a reparametrization of `γ.trans δ`.
theorem loop_pointwise_mul_homotopic_trans (γ δ : Path (1 : G) 1) :
    ((γ.mul δ).cast (one_mul (1 : G)).symm (one_mul (1 : G)).symm).Homotopic (γ.trans δ) := by
  have he : (IsTopologicalGroup.toHSpace G).e = 1 := rfl
  have hq := @loop_hmul_class_eq_trans G _ (IsTopologicalGroup.toHSpace G) ⟦γ⟧ ⟦δ⟧
  have hq' := congrArg (fun z : Path.Homotopic.Quotient
      (IsTopologicalGroup.toHSpace G).e (IsTopologicalGroup.toHSpace G).e =>
    z.cast he.symm he.symm) hq
  rw [← Path.Homotopic.Quotient.eq]
  convert hq' using 1 <;> simp [loop_hmul_class, Path.mul,
    Path.Homotopic.Quotient.mk''_eq_mk, Path.Homotopic.prod_lift,
    ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_cast] ; rfl

/-- Multiplication in the fundamental group at the unit of a topological space with
continuous unital multiplication is commutative. No associativity assumption is needed. -/
theorem fundamentalGroup_mul_comm_of_continuousMul (a b : FundamentalGroup G (1 : G)) :
    a * b = b * a := by
  exact @fundamentalGroup_mul_comm G _ (IsTopologicalGroup.toHSpace G) a b

end ContinuousMul

namespace FundamentalGroup

/-- For reflexive basepoint transport, the induced homomorphism is the ordinary map
on fundamental groups. -/
theorem mapOfEq_rfl {f : C(X, Y)} (x : X) :
    map f x = mapOfEq f rfl := by
  ext q
  rw [mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The homomorphism on fundamental groups induced by a composite of continuous maps is
the composite of the induced homomorphisms, with basepoints transported along the two
given equalities. -/
theorem mapOfEq_comp (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    mapOfEq (g.comp f) ((congrArg g hf).trans hg) =
      (mapOfEq g hg).comp (mapOfEq f hf) := by
  cases hf
  cases hg
  change mapOfEq (g.comp f) (x := x) rfl =
    (mapOfEq g (x := f x) rfl).comp (mapOfEq f (x := x) rfl)
  rw [← mapOfEq_rfl (f := g.comp f) x, ← mapOfEq_rfl (f := g) (f x),
    ← mapOfEq_rfl (f := f) x]
  exact fundamentalGroupMap_comp f g x

/-- If `r` retracts `i`, the homomorphism induced by `r`, transported back to `x`,
is a left inverse to the homomorphism induced by `i` at `x`. -/
theorem mapOfEq_comp_eq_id_of_retraction (i : C(X, Y)) (x : X) (r : C(Y, X))
    (hbase : r (i x) = x) (hret : r.comp i = ContinuousMap.id X) :
    (mapOfEq r hbase).comp (map i x) = MonoidHom.id (FundamentalGroup X x) := by
  have map_id (k : C(X, X)) (hk : k = ContinuousMap.id X) (hx : k x = x) :
      mapOfEq k hx = MonoidHom.id (FundamentalGroup X x) := by
    subst k
    exact (mapOfEq_rfl (f := ContinuousMap.id X) x).symm.trans (fundamentalGroupMap_id x)
  rw [mapOfEq_rfl (f := i) x, ← mapOfEq_comp i r (rfl : i x = i x) hbase]
  exact map_id (r.comp i) hret hbase

/-- If `r` retracts `i` and the fundamental group at `i x` is trivial, then the
fundamental group at `x` is trivial: its identity factors through the group at `i x`. -/
theorem subsingleton_of_retraction (i : C(X, Y)) (x : X) (r : C(Y, X))
    (hret : r.comp i = ContinuousMap.id X) (hsub : Subsingleton (FundamentalGroup Y (i x))) :
    Subsingleton (FundamentalGroup X x) := by
  have hbase : r (i x) = x := ContinuousMap.congr_fun hret x
  have hcomp := mapOfEq_comp_eq_id_of_retraction i x r hbase hret
  refine ⟨fun γ δ ↦ ?_⟩
  have himage : map i x γ = map i x δ := hsub.elim _ _
  simpa only [← MonoidHom.comp_apply, hcomp, MonoidHom.id_apply] using
    congrArg (mapOfEq r hbase) himage

section TopologicalGroup

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The class of a loop at the identity multiplied by the class of its pointwise inverse
is the identity in the fundamental group. -/
private theorem pointwiseInvLoopClass_mul_eq_one (δ : Path (1 : G) 1) :
    fromPath (.mk δ) * fromPath (.mk (δ.inv.cast inv_one.symm inv_one.symm)) = 1 := by
  let δinv : Path (1 : G) 1 := δ.inv.cast inv_one.symm inv_one.symm
  have hmul_refl :
      (δinv.mul δ).cast (one_mul (1 : G)).symm (one_mul (1 : G)).symm =
        Path.refl (1 : G) := by
    ext t
    change (δ t)⁻¹ * δ t = 1
    exact inv_mul_cancel (δ t)
  have hhom := loop_pointwise_mul_homotopic_trans δinv δ
  rw [hmul_refl] at hhom
  apply End.ext
  exact Path.Homotopic.Quotient.eq.mpr hhom.symm

/-- Pointwise inversion of a loop at the identity represents the same fundamental-group
class as path reversal. -/
theorem pointwiseInvLoopClass_eq_symm (δ : Path (1 : G) 1) :
    fromPath (.mk (δ.inv.cast inv_one.symm inv_one.symm)) = fromPath (.mk δ.symm) := by
  have hinv := (inv_eq_of_mul_eq_one_right (pointwiseInvLoopClass_mul_eq_one δ)).symm
  rw [FundamentalGroup.inv_def] at hinv
  exact hinv

end TopologicalGroup

end FundamentalGroup

end
