module

public import ReasLib.AlgebraicTopology.Groupoid.Covering.Morphisms
public import ReasLib.Topology.Covering.Regular
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Homeomorph.Defs

public section

open CategoryTheory
open CategoryTheory.Groupoid.CategoryTheory
open FundamentalGroupoid
open scoped FundamentalGroup
open scoped Pointwise

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]

namespace ContinuousMap

/-- Automorphisms over the base of a continuous map act on its domain by evaluation. -/
instance deckMulAction (p : C(E, B)) :
    MulAction (Aut (Over.mk (TopCat.ofHom p))) E where
  smul α x := α.hom.left.hom x
  -- The identity automorphism evaluates to the identity self-map of `E`.
  one_smul x := by
    rfl
  -- Multiplication in `Aut` is composition, so evaluation is associative.
  mul_smul α β x := by
    rfl

/-- Evaluation by an automorphism over the base preserves the image under the continuous map. -/
-- Proof sketch: the defining commutative triangle of a morphism in the over-category says exactly
-- that `p ∘ α = p`.
theorem apply_deck_smul
    (p : C(E, B)) (α : Aut (Over.mk (TopCat.ofHom p))) (x : E) :
    p (α • x) = p x := by
  -- Evaluate the commutative triangle `p ∘ α = p` at the chosen point `x`.
  exact Over.topCatHom_mem_fiber α.hom (b := p x) ⟨x, rfl⟩

/-- A continuous map is constant on orbits under its automorphisms over the base. -/
-- Proof sketch: two points in the same orbit differ by applying some covering automorphism, and
-- the previous lemma shows that `p` is invariant under that action.
private theorem apply_eq_of_deckOrbitRel (p : C(E, B)) {x y : E}
    (hxy : MulAction.orbitRel (Aut (Over.mk (TopCat.ofHom p))) E x y) :
    p x = p y := by
  rcases hxy with ⟨α, hα⟩
  -- Orbit-related points differ by a deck transformation, and deck transformations preserve `p`.
  simpa [hα] using apply_deck_smul p α y

/-- The continuous map induced by `p` on the orbit quotient of its automorphisms over the base. -/
def deckOrbitProjection (p : C(E, B)) :
    C(MulAction.orbitRel.Quotient (Aut (Over.mk (TopCat.ofHom p))) E, B) :=
  ⟨fun x ↦ Quotient.liftOn' x p (fun _ _ hxy ↦ apply_eq_of_deckOrbitRel p hxy),
    p.continuous.quotient_liftOn' (fun _ _ hxy ↦ apply_eq_of_deckOrbitRel p hxy)⟩

/-- The descended map sends the orbit of a point to its image under `p`. -/
@[simp] theorem deckOrbitProjection_mk (p : C(E, B)) (x : E) :
    deckOrbitProjection p (Quotient.mk'' x) = p x := by
  unfold deckOrbitProjection
  rfl

/-- Deck transformations act on the fiber over `p e` by restricting evaluation to the fiber. -/
@[expose, reducible] noncomputable def deckFiberMulAction
    (p : C(E, B)) (e : E) :
    MulAction (Aut (Over.mk (TopCat.ofHom p))) (p ⁻¹' {p e}) where
  smul α := IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun (p e) α.hom
  one_smul x :=
    congrFun (IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun_id (p := p) (p e)) x
  mul_smul α β x :=
    congrFun (IsPathConnectedCoveringMap.coveringSpaceHomToFiberFun_comp (p := p)
      (p e) β.hom α.hom) x

/-- The underlying point of a restricted deck translate is the total-space translate. -/
@[simp] theorem deckFiberMulAction_smul_val (p : C(E, B)) (e : E)
    (α : Aut (Over.mk (TopCat.ofHom p))) (x : p ⁻¹' {p e}) :
    ((deckFiberMulAction p e).smul α x).1 = α • x.1 := rfl

/-- Deck evaluation is pretransitive on the fiber over `p e` when any point of that fiber can
be sent to any other by an automorphism over the base. -/
abbrev deckFiberMulAction.IsPretransitive (p : C(E, B)) (e : E) : Prop :=
  @MulAction.IsPretransitive (Aut (Over.mk (TopCat.ofHom p))) (p ⁻¹' {p e})
    (deckFiberMulAction p e).toSMul

end ContinuousMap

namespace IsPathConnectedCoveringMap

variable {p : C(E, B)}

/-- The subgroup attached to a categorical fiber point, obtained by
transporting the image of the corresponding vertex-group map to the chosen base vertex. -/
private def fiberPointSubgroup
    {E' B' : Type u} [Groupoid E'] [Groupoid B'] {q : E' ⥤ B'} {b : B'}
    (x : q.Fiber b) : Subgroup (b ⟶ b) :=
  x.2 ▸ (q.mapVertexGroup x.1).range

/-- An equivariant bijection preserves stabilizers. -/
private theorem stabilizer_eq_of_equivariant_bijective
    {G S : Type u} [Group G] [MulAction G S] (σ : S → S) (hσ : Function.Bijective σ)
    (hσ_eqv : ∀ (g : G) (x : S), σ (g • x) = g • σ x) (s : S) :
    MulAction.stabilizer G (σ s) = MulAction.stabilizer G s := by
  ext g
  constructor
  · intro hg
    -- Injectivity lets us pull the fixed-point condition back through `σ`.
    change g • s = s
    apply hσ.1
    calc
      σ (g • s) = g • σ s := hσ_eqv g s
      _ = σ s := hg
  · intro hg
    -- Equivariance pushes a fixed-point condition forward through `σ`.
    change g • σ s = σ s
    rw [← hσ_eqv g s, hg]

/-- Transporting the induced categorical fiber map of a deck
transformation across `fundamentalGroupoidMapFiberEquiv` recovers the ordinary deck action on the
fiber over `p e`. -/
private theorem fundamentalGroupoidFiberEquiv_deck_smul
    (hp : IsPathConnectedCoveringMap p) (e : E) (α : Aut (Over.mk (TopCat.ofHom p)))
    (x : hp.fundamentalGroupoidMap.Fiber (mk (p e))) :
    hp.fundamentalGroupoidMapFiberEquiv (p e)
        (Functor.IsCovering.mapOfCoveringsToFiberFun
          (mk (p e))
          (hp.toFundamentalGroupoidCoveringHom hp α.hom)
          x) =
      (p.deckFiberMulAction e).smul α (hp.fundamentalGroupoidMapFiberEquiv (p e) x) := by
  -- Both constructions evaluate the same deck transformation on the underlying point of the
  -- chosen fiber.
  apply Subtype.ext
  rfl

/-- Moving the chosen fiber point by a deck transformation preserves
the transported categorical subgroup in the base vertex group. -/
private theorem fiberPointSubgroup_eq_of_deck_smul
    (hp : IsPathConnectedCoveringMap p) (e : E) (x : p ⁻¹' {p e})
    (α : Aut (Over.mk (TopCat.ofHom p)))
    (hα : (p.deckFiberMulAction e).smul α ⟨e, rfl⟩ = x) :
    fiberPointSubgroup ((hp.fundamentalGroupoidMapFiberEquiv (p e)).symm x) =
      fiberPointSubgroup ((hp.fundamentalGroupoidMapFiberEquiv (p e)).symm ⟨e, rfl⟩) := by
  let ξ₀ : hp.fundamentalGroupoidMap.Fiber (mk (p e)) :=
    (hp.fundamentalGroupoidMapFiberEquiv (p e)).symm ⟨e, rfl⟩
  let σ := Functor.IsCovering.mapOfCoveringsToFiberFun (mk (p e))
    (hp.toFundamentalGroupoidCoveringHom hp α.hom)
  have hσ : Function.Bijective σ := by
    let equiv := hp.fundamentalGroupoidMapFiberEquiv (p e)
    have hcomp : equiv ∘ σ = (p.deckFiberMulAction e).smul α ∘ equiv :=
      funext (fundamentalGroupoidFiberEquiv_deck_smul hp e α)
    have hsmul := @MulAction.bijective _ _ _ (p.deckFiberMulAction e) α
    have hbij : Function.Bijective (equiv ∘ σ) := hcomp ▸ (hsmul.comp equiv.bijective)
    exact ⟨fun _ _ h ↦ hbij.injective (congrArg equiv h), fun y ↦ by
      obtain ⟨z, hz⟩ := hbij.surjective (equiv y)
      exact ⟨z, equiv.injective hz⟩⟩
  have hmap : σ ξ₀ = (hp.fundamentalGroupoidMapFiberEquiv (p e)).symm x := by
    apply (hp.fundamentalGroupoidMapFiberEquiv (p e)).injective
    simpa [σ, ξ₀] using
      (fundamentalGroupoidFiberEquiv_deck_smul hp e α ξ₀).trans
        (by simpa [ξ₀] using hα)
  let hq := hp.fundamentalGroupoidMap_isCovering
  let action := Functor.IsCovering.fiberTranslationMulAction hq (mk (p e))
  let stabilizer := @MulAction.stabilizer _ _ _ action
  calc
    fiberPointSubgroup ((hp.fundamentalGroupoidMapFiberEquiv (p e)).symm x) =
        stabilizer ((hp.fundamentalGroupoidMapFiberEquiv (p e)).symm x) :=
      Functor.IsCovering.mapVertexGroup_range_eq_fiberTranslation_stabilizer hq _
    _ = stabilizer (σ ξ₀) := congrArg stabilizer hmap.symm
    _ = stabilizer ξ₀ :=
      @stabilizer_eq_of_equivariant_bijective _ _ _ action σ hσ
        (Functor.IsCovering.mapOfCoveringsToFiberFun_comm hq hq (mk (p e))
          (hp.toFundamentalGroupoidCoveringHom hp α.hom)) ξ₀
    _ = fiberPointSubgroup ξ₀ :=
      (Functor.IsCovering.mapVertexGroup_range_eq_fiberTranslation_stabilizer hq ξ₀).symm

/-- At the distinguished categorical fiber point over `p e`, the
transported subgroup is the image of the induced vertex-group map. -/
private theorem fiberPointSubgroup_basepoint
    (hp : IsPathConnectedCoveringMap p) (e : E) :
    fiberPointSubgroup ((hp.fundamentalGroupoidMapFiberEquiv (p e)).symm ⟨e, rfl⟩) =
      (hp.fundamentalGroupoidMap.mapVertexGroup (mk e)).range := by
  -- At the literal basepoint, the transported subgroup is definitionally the induced image.
  rfl

/-- If deck transformations act pretransitively on the fiber over `p e` of a path-connected
covering map, the image of `π₁(E, e)` is normal in `π₁(B, p e)`. -/
-- Proof sketch: pretransitivity identifies the stabilizers of different points in the chosen
-- fiber, forcing the subgroup `p_*(π₁(E,e))` to be normal.
theorem normal_fundamentalGroup_map_range_of_deckPretransitive
    (hp : IsPathConnectedCoveringMap p) (e : E)
    (htrans : ContinuousMap.deckFiberMulAction.IsPretransitive p e) :
    ((FundamentalGroup.map p e).range).Normal := by
  let ξ₀ : hp.fundamentalGroupoidMap.Fiber (mk (p e)) :=
    (hp.fundamentalGroupoidMapFiberEquiv (p e)).symm ⟨e, rfl⟩
  have hnormal : (fiberPointSubgroup ξ₀).Normal := by
    constructor
    intro n hn g
    rcases Functor.IsCovering.exists_fiberPoint_mapVertexGroup_range_eq_conjugate
        hp.fundamentalGroupoidMap_isCovering ξ₀ g with ⟨ξ, hξ⟩
    let x : p ⁻¹' {p e} := hp.fundamentalGroupoidMapFiberEquiv (p e) ξ
    -- Pretransitivity moves the distinguished fiber point to the new categorical point.
    obtain ⟨α, hα⟩ := htrans.exists_smul_eq ⟨e, rfl⟩ x
    have hsub : fiberPointSubgroup ξ = fiberPointSubgroup ξ₀ := by
      -- The earlier deck-invariance lemma collapses the subgroup at `ξ` back to the base subgroup.
      simpa [x, ξ₀] using fiberPointSubgroup_eq_of_deck_smul hp e x α hα
    have hconj : MulAut.conj g • fiberPointSubgroup ξ₀ = fiberPointSubgroup ξ₀ := by
      calc
        MulAut.conj g • fiberPointSubgroup ξ₀ = fiberPointSubgroup ξ := by
          symm
          exact hξ
        _ = fiberPointSubgroup ξ₀ := hsub
    have hmem : MulAut.conj g • n ∈ MulAut.conj g • fiberPointSubgroup ξ₀ :=
      Subgroup.smul_mem_pointwise_smul n (MulAut.conj g) (fiberPointSubgroup ξ₀) hn
    exact hconj ▸ hmem
  have hnormal' : (hp.fundamentalGroupoidMap.mapVertexGroup (mk e)).range.Normal := by
    rw [← fiberPointSubgroup_basepoint hp e]
    exact hnormal
  constructor
  intro n hn g
  have hn' : n.toPath ∈ (hp.fundamentalGroupoidMap.mapVertexGroup (mk e)).range := by
    obtain ⟨loop, hloop⟩ := hn
    exact ⟨loop.toPath, hloop⟩
  -- End multiplication reverses categorical composition, so use inverse conjugation.
  obtain ⟨loop, hloop⟩ := Subgroup.Normal.conj_mem' hnormal' n.toPath hn' g.toPath
  refine ⟨loop, ?_⟩
  change (FundamentalGroupoid.map p).map loop =
    Groupoid.inv g.toArrow ≫ (n.toArrow ≫ g.toArrow)
  exact hloop.trans (Category.assoc _ _ _)

/-- Applying a deck transformation to the endpoint of a lifted path
matches lifting the same base path from the translated starting point. -/
private theorem deck_smul_liftPath_endpoint
    (hp : IsPathConnectedCoveringMap p) (α : Aut (Over.mk (TopCat.ofHom p)))
    {b₀ b₁ : B} (γ : Path b₀ b₁) (x : p ⁻¹' {b₀}) :
    α.hom.left.hom (hp.isCoveringMap.liftPath γ x.1 (γ.source.trans x.2.symm) 1) =
      hp.isCoveringMap.liftPath γ (α • x.1)
        (by
          rw [p.apply_deck_smul α x.1]
          exact γ.source.trans x.2.symm) 1 := by
  let hxα : γ 0 = p (α • x.1) := by
    rw [p.apply_deck_smul α x.1]
    exact γ.source.trans x.2.symm
  have hLiftEq :
      α.hom.left.hom.comp (hp.isCoveringMap.liftPath γ x.1 (γ.source.trans x.2.symm)) =
        hp.isCoveringMap.liftPath γ (α • x.1) hxα := by
    -- Both lifts project to `γ` and start at the translated point, so uniqueness identifies them.
    apply (hp.isCoveringMap.eq_liftPath_iff' hxα).2
    constructor
    · ext t
      exact (p.apply_deck_smul α
        (hp.isCoveringMap.liftPath γ x.1 (γ.source.trans x.2.symm) t)).trans
        (congr_fun (hp.isCoveringMap.liftPath_lifts γ x.1 (γ.source.trans x.2.symm)) t)
    · calc
        (α.hom.left.hom.comp (hp.isCoveringMap.liftPath γ x.1 (γ.source.trans x.2.symm))) 0 =
            α.hom.left.hom ((hp.isCoveringMap.liftPath γ x.1 (γ.source.trans x.2.symm)) 0) := by
              rfl
        _ = α.hom.left.hom x.1 := by
              rw [hp.isCoveringMap.liftPath_zero]
        _ = α • x.1 := by
              rfl
  -- Evaluate the identified lifts at the endpoint.
  exact congrArg (fun f : C(unitInterval, E) => f 1) hLiftEq

/-- Deck transformations commute with fiber translation along a base
path class. -/
private theorem deck_smul_fiberTranslationMap
    (hp : IsPathConnectedCoveringMap p) (α : Aut (Over.mk (TopCat.ofHom p)))
    {b₀ b₁ : B} (f : mk b₀ ⟶ mk b₁) (x : p ⁻¹' {b₀}) :
    hp.fiberTranslationMap f
      ⟨α • x.1, by
        simpa [x.2] using (p.apply_deck_smul α x.1).trans x.2⟩ =
      ⟨α • (hp.fiberTranslationMap f x).1, by
        simpa using (p.apply_deck_smul α (hp.fiberTranslationMap f x).1).trans
          (hp.fiberTranslationMap f x).2⟩ := by
  -- Represent the groupoid arrow by a path and compute the lifted endpoints.
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
  let xα : p ⁻¹' {b₀} :=
    ⟨α • x.1, by
      simpa [x.2] using (p.apply_deck_smul α x.1).trans x.2⟩
  have hleft := IsPathConnectedCoveringMap.fiberTranslationMap_fromPath_eq_liftPath_endpoint
    hp γ xα
  have hright := IsPathConnectedCoveringMap.fiberTranslationMap_fromPath_eq_liftPath_endpoint
    hp γ x
  apply Subtype.ext
  -- Rewrite both fiber translations to lifted-path endpoints and then compare those endpoints.
  change (hp.fiberTranslationMap (fromPath (.mk γ)) xα).1 =
    α.hom.left.hom (hp.fiberTranslationMap (fromPath (.mk γ)) x).1
  calc
    ↑(hp.fiberTranslationMap (fromPath (Path.Homotopic.Quotient.mk γ)) xα) =
        hp.isCoveringMap.liftPath γ xα.1 (γ.source.trans xα.2.symm) 1 := by
          simpa using congrArg Subtype.val hleft
    _ = α.hom.left.hom (hp.isCoveringMap.liftPath γ x.1 (γ.source.trans x.2.symm) 1) := by
          exact (deck_smul_liftPath_endpoint hp α γ x).symm
    _ = α.hom.left.hom (hp.fiberTranslationMap (fromPath (Path.Homotopic.Quotient.mk γ)) x).1 := by
          simpa using congrArg (fun z => α.hom.left.hom z) (congrArg Subtype.val hright).symm

/-- Fiber translation along a groupoid morphism and then back along
its inverse returns the original point of the fiber. -/
private theorem fiberTranslationMap_apply_inv
    (hp : IsPathConnectedCoveringMap p) {b₀ b₁ : B} (f : mk b₀ ⟶ mk b₁)
    (x : p ⁻¹' {b₁}) :
    hp.fiberTranslationMap f (hp.fiberTranslationMap (CategoryTheory.Groupoid.inv f) x) = x := by
  -- Transport the categorical inverse-translation identity to the ordinary fiber.
  apply (hp.fundamentalGroupoidMapFiberEquiv b₁).symm.injective
  calc
    (hp.fundamentalGroupoidMapFiberEquiv b₁).symm
        (hp.fiberTranslationMap f (hp.fiberTranslationMap (CategoryTheory.Groupoid.inv f) x))
        = Functor.IsCovering.fiberTranslationMap hp.fundamentalGroupoidMap_isCovering f
            (Functor.IsCovering.fiberTranslationMap hp.fundamentalGroupoidMap_isCovering
              (CategoryTheory.Groupoid.inv f)
              ((hp.fundamentalGroupoidMapFiberEquiv b₁).symm x)) := by
                simp [IsPathConnectedCoveringMap.fiberTranslationMap, Function.comp]
    _ = Functor.IsCovering.fiberTranslationMap hp.fundamentalGroupoidMap_isCovering
          (CategoryTheory.Groupoid.inv f ≫ f)
          ((hp.fundamentalGroupoidMapFiberEquiv b₁).symm x) := by
            -- Compose the two categorical transport maps before comparing with the identity.
            symm
            exact congrFun
              (Functor.IsCovering.fiberTranslationMap_comp hp.fundamentalGroupoidMap_isCovering
                (CategoryTheory.Groupoid.inv f) f)
              ((hp.fundamentalGroupoidMapFiberEquiv b₁).symm x)
    _ = Functor.IsCovering.fiberTranslationMap hp.fundamentalGroupoidMap_isCovering
          (𝟙 (mk b₁))
          ((hp.fundamentalGroupoidMapFiberEquiv b₁).symm x) := by
            simp
    _ = (hp.fundamentalGroupoidMapFiberEquiv b₁).symm x := by
          exact congrFun
            (Functor.IsCovering.fiberTranslationMap_id hp.fundamentalGroupoidMap_isCovering
              (mk b₁))
            ((hp.fundamentalGroupoidMapFiberEquiv b₁).symm x)

/-- Under the chosen-fiber transitivity hypothesis, two points of
`E` lie in the same deck-transformation orbit exactly when they have the same image in `B`. -/
theorem deckOrbitRel_iff
    [PathConnectedSpace B]
    (hp : IsPathConnectedCoveringMap p) (e : E)
    (htrans : ContinuousMap.deckFiberMulAction.IsPretransitive p e)
    {x y : E} :
    MulAction.orbitRel (Aut (Over.mk (TopCat.ofHom p))) E x y ↔ p x = p y := by
  constructor
  · exact ContinuousMap.apply_eq_of_deckOrbitRel p
  · intro hxy
    let γ : Path (p e) (p x) := PathConnectedSpace.somePath (p e) (p x)
    let f : mk (p e) ⟶ mk (p x) := fromPath (.mk γ)
    let x' : p ⁻¹' {p x} := ⟨x, rfl⟩
    let y' : p ⁻¹' {p x} := ⟨y, hxy.symm⟩
    let x₀ : p ⁻¹' {p e} := hp.fiberTranslationMap (CategoryTheory.Groupoid.inv f) x'
    let y₀ : p ⁻¹' {p e} := hp.fiberTranslationMap (CategoryTheory.Groupoid.inv f) y'
    -- Pull both points back to the chosen fiber and use pretransitivity there.
    obtain ⟨α, hα⟩ := htrans.exists_smul_eq y₀ x₀
    have hα' : ⟨α • y₀.1, by
          simpa [y₀.2] using (p.apply_deck_smul α y₀.1).trans y₀.2⟩ = x₀ := by
      exact hα
    have hpush := deck_smul_fiberTranslationMap hp α f y₀
    rw [hα'] at hpush
    have hpush : hp.fiberTranslationMap f x₀ =
        ⟨α • (hp.fiberTranslationMap f y₀).1, by
          simpa using (p.apply_deck_smul α (hp.fiberTranslationMap f y₀).1).trans
            (hp.fiberTranslationMap f y₀).2⟩ := by
      -- Push the chosen-fiber deck transformation forward along `f`.
      exact hpush
    have hxback : hp.fiberTranslationMap f x₀ = x' := by
      simpa [x₀] using fiberTranslationMap_apply_inv hp f x'
    have hyback : hp.fiberTranslationMap f y₀ = y' := by
      simpa [y₀] using fiberTranslationMap_apply_inv hp f y'
    have hxval : (hp.fiberTranslationMap f x₀).1 = x := by
      simpa [x'] using congrArg Subtype.val hxback
    have hyval : (hp.fiberTranslationMap f y₀).1 = y := by
      simpa [y'] using congrArg Subtype.val hyback
    have hpushval : α • (hp.fiberTranslationMap f y₀).1 = (hp.fiberTranslationMap f x₀).1 := by
      simpa using (congrArg Subtype.val hpush).symm
    -- Translating back recovers the original points, so `x` and `y` lie in the same orbit.
    refine ⟨α, ?_⟩
    calc
      α • y = α • (hp.fiberTranslationMap f y₀).1 := by
        rw [hyval]
      _ = (hp.fiberTranslationMap f x₀).1 := hpushval
      _ = x := hxval

/-- If the base is path connected and the restricted deck-transformation action on one fiber is
pretransitive, then the canonical map from `E / Aut(E)` to `B` is a homeomorphism. -/
-- Proof sketch: path connectedness transports fiberwise pretransitivity from the chosen fiber to
-- every fiber by lifting base paths and using uniqueness of path lifting for deck
-- transformations. The descended map is then bijective and inherits openness from the
-- covering map, which is open on evenly covered neighborhoods.
theorem isHomeomorph_deckOrbitProjection_of_deckPretransitive
    [PathConnectedSpace B]
    (hp : IsPathConnectedCoveringMap p) (e : E)
    (htrans : ContinuousMap.deckFiberMulAction.IsPretransitive p e) :
    IsHomeomorph (p.deckOrbitProjection) := by
  refine ⟨(p.deckOrbitProjection).continuous, ?_, ?_⟩
  · intro U hU
    let orbitRel := MulAction.orbitRel (Aut (Over.mk (TopCat.ofHom p))) E
    let orbitMk := @Quotient.mk' E orbitRel
    have hpre : IsOpen (orbitMk ⁻¹' U) :=
      (@isQuotientMap_quotient_mk' E _ orbitRel).continuous.isOpen_preimage U hU
    have himage : p.deckOrbitProjection '' U = p '' (orbitMk ⁻¹' U) := by
      -- The descended orbit map has the same image as `p` on representatives of `U`.
      ext b
      constructor
      · rintro ⟨q, hq, hqeq⟩
        obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
        exact ⟨x, hq, hqeq⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Quotient.mk'' x, hx, rfl⟩
    rw [himage]
    -- The original covering map is open, so the descended orbit map is open as well.
    exact hp.isCoveringMap.isOpenMap _ hpre
  · constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) hq
      -- Equal images mean the representatives have the same basepoint, hence are orbit-related.
      exact Quotient.eq''.2
        ((deckOrbitRel_iff hp e htrans).2
          (by simpa only [ContinuousMap.deckOrbitProjection_mk] using hxy))
    · intro b
      -- Surjectivity is inherited directly from the covering map.
      obtain ⟨x, rfl⟩ := hp.surjective b
      exact ⟨Quotient.mk'' x, rfl⟩

/-- A path-connected covering map is regular at `e` if deck transformations act
pretransitively on the fiber over `p e`. -/
theorem isRegularCoveringMap_of_deckPretransitive
    (hp : IsPathConnectedCoveringMap p) (e : E)
    (htrans : ContinuousMap.deckFiberMulAction.IsPretransitive p e) :
    IsRegularCoveringMap p e := by
  refine
    { toIsPathConnectedCoveringMap := hp
      normal_fundamentalGroup_map_range := ?_ }
  exact normal_fundamentalGroup_map_range_of_deckPretransitive hp e htrans

/-- Over a locally path-connected, path-connected base, pretransitivity of deck transformations
on the fiber over `p e` implies regularity at `e` and makes the descended orbit projection a
homeomorphism onto the base. -/
theorem regular_and_isHomeomorph_deckOrbitProjection_of_deckPretransitive
    [LocallyPathConnectedSpace B] [PathConnectedSpace B]
    (hp : IsPathConnectedCoveringMap p) (e : E)
    (htrans : ContinuousMap.deckFiberMulAction.IsPretransitive p e) :
    IsRegularCoveringMap p e ∧
      IsHomeomorph (p.deckOrbitProjection) := by
  exact
    ⟨isRegularCoveringMap_of_deckPretransitive hp e htrans,
      isHomeomorph_deckOrbitProjection_of_deckPretransitive hp e htrans⟩

end IsPathConnectedCoveringMap
