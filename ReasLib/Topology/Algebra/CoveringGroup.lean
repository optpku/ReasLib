/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Homotopy.Lifting
public import ReasLib.AlgebraicTopology.FundamentalGroup
public import ReasLib.Topology.Connected.LocallyPathConnected

/-!
# Group structures on covering spaces

Let a connected, locally path-connected space cover a topological group, and
choose a point over the identity. Multiplication and inversion on the base
have unique continuous lifts that take the chosen basepoint inputs to that
point. Uniqueness of lifts gives the group laws, so the covering space becomes
a topological group and the covering map a continuous homomorphism.

If the base group is commutative, the lifted group is commutative as well.
-/

@[expose] public section

universe u v

open scoped FundamentalGroup

namespace IsCoveringMap

section Group

variable {H : Type u} {G : Type v}
  [TopologicalSpace H] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [ConnectedSpace H] [LocallyPathConnectedSpace H]
  {p : H → G}

variable (hp : IsCoveringMap p) (e : p ⁻¹' ({1} : Set G))

/-- The multiplication map on `G` pulled back along the covering map
`p`. -/
private def coveringBaseMul : C(H × H, G) :=
  { toFun := fun z ↦ p z.1 * p z.2
    continuous_toFun := (hp.continuous.comp continuous_fst).mul (hp.continuous.comp continuous_snd) }

/-- The inversion map on `G` pulled back along the covering map `p`. -/
private def coveringBaseInv : C(H, G) :=
  { toFun := fun x ↦ (p x)⁻¹
    continuous_toFun := hp.continuous.inv }

omit [Group G] [IsTopologicalGroup G] [ConnectedSpace H] [LocallyPathConnectedSpace H] in
include hp in
/-- Two continuous lifts through the fixed covering map agree on a
preconnected domain once their composites with `p` agree and they match at one point. -/
private theorem coveringLiftExt
    {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (f g : C(A, H)) {a₀ : A}
    (hcomp : p ∘ f = p ∘ g) (hbase : f a₀ = g a₀) :
    f = g := by
  -- Uniqueness of lifts for coverings reduces equality of continuous maps to one point check.
  ext a
  exact congrFun (hp.eq_of_comp_eq f.continuous g.continuous hcomp a₀ hbase) a

omit [ConnectedSpace H] [LocallyPathConnectedSpace H] in
/-- The image of the base multiplication map on
`π₁(H × H, (e, e))` lands in the covering subgroup determined by `p`. -/
private theorem coveringBaseMul_range_le
    (he_mul : p e = coveringBaseMul hp (e, e)) :
    (FundamentalGroup.map (coveringBaseMul hp) (e, e)).range ≤
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he_mul).range := by
  intro x hx
  rcases MonoidHom.mem_range.mp hx with ⟨γ, rfl⟩
  rcases γ with ⟨γ⟩
  change Path.Homotopic.Quotient ((e : H), (e : H)) ((e : H), (e : H)) at γ
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    let γ₁ : Path (e : H) (e : H) := γ.map continuous_fst
    let γ₂ : Path (e : H) (e : H) := γ.map continuous_snd
    refine MonoidHom.mem_range.mpr ⟨FundamentalGroup.fromPath (.mk (γ₁.trans γ₂)), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    change
      Path.Homotopic.Quotient.mk (((γ₁.trans γ₂).map hp.continuous).cast he_mul.symm he_mul.symm) =
        Path.Homotopic.Quotient.mk (γ.map (coveringBaseMul hp).continuous)
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    have hb : coveringBaseMul hp ((e : H), (e : H)) = 1 := by
      change p e * p e = 1
      rw [he_one, mul_one]
    let δ₁ : Path (1 : G) 1 := (γ₁.map hp.continuous).cast he_one.symm he_one.symm
    let δ₂ : Path (1 : G) 1 := (γ₂.map hp.continuous).cast he_one.symm he_one.symm
    have hmul : (γ.map (coveringBaseMul hp).continuous).cast hb.symm hb.symm =
        (δ₁.mul δ₂).cast (one_mul (1 : G)).symm (one_mul (1 : G)).symm := by
      ext t
      rfl
    have htrans : (((γ₁.trans γ₂).map hp.continuous).cast he_one.symm he_one.symm) =
        δ₁.trans δ₂ := by
      rw [Path.map_trans]
      ext t
      rfl
    have hnorm := Path.Homotopic.Quotient.eq.mpr (loop_pointwise_mul_homotopic_trans δ₁ δ₂)
    rw [← hmul, ← htrans] at hnorm
    have hback := congrArg (fun q : Path.Homotopic.Quotient (1 : G) 1 ↦ q.cast hb hb) hnorm
    have hcast : hb.trans he_one.symm = he_mul.symm := Subsingleton.elim _ _
    have hcancel : hb.trans hb.symm = rfl := Subsingleton.elim _ _
    simpa only [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast,
      hcast, hcancel, Path.Homotopic.Quotient.cast_rfl_rfl] using hback.symm

include hp in
/-- For a connected locally path-connected covering space `H` over a
topological group `G`, the base multiplication has a unique continuous lift sending `(e, e)` to
`e`. The identity laws are then forced by uniqueness of lifts. -/
-- Proof sketch: apply the covering-space lifting theorem to the base multiplication
-- `fun z : H × H ↦ p z.1 * p z.2`, using the chosen point `(e, e)` over `1`. Uniqueness follows
-- from uniqueness of point-preserving lifts.
theorem existsUnique_liftedGroupMul
    : ∃! m : C(H × H, H), m (e, e) = e ∧
        ∀ z : H × H, p (m z) = p z.1 * p z.2 := by
  have he_mul : p e = coveringBaseMul hp (e, e) := by
    -- The chosen point `e` lies over the identity, so the base multiplication also sends `(e,e)`
    -- to that identity.
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    simp [coveringBaseMul, he_one]
  -- Apply the covering lifting criterion to the base multiplication map.
  rcases @IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le H G (H × H)
      _ _ _ p hp (PathConnectedSpace.of_locallyPathConnectedSpace (X := H × H)) _
      (f := coveringBaseMul hp) (a₀ := (e, e)) (e₀ := e)
      (he := he_mul) (le := coveringBaseMul_range_le hp e he_mul) with
    ⟨m, hm, huniq⟩
  refine ⟨m, ?_, ?_⟩
  · refine ⟨hm.1, ?_⟩
    intro z
    -- Read the lift equation pointwise.
    exact congrArg (fun f : H × H → G ↦ f z) hm.2
  · intro m' hm'
    -- Any other point-preserving lift is equal by uniqueness in the lifting theorem.
    apply huniq
    refine ⟨hm'.1, ?_⟩
    ext z
    exact hm'.2 z

/-- The continuous lift of base multiplication selected by its unique value `e` at `(e, e)`. -/
noncomputable def liftedGroupMul
    : C(H × H, H) :=
  Classical.choose (ExistsUnique.exists (existsUnique_liftedGroupMul hp e))

/-- The canonical lifted multiplication is the unique lift fixing `(e, e)` and covering the base
multiplication. -/
-- Proof sketch: apply `Classical.choose_spec` to the unique-existence theorem for
-- `liftedGroupMul`.
theorem liftedGroupMul_spec
    : liftedGroupMul hp e (e, e) = e ∧
        ∀ z : H × H, p (liftedGroupMul hp e z) = p z.1 * p z.2 := by
  -- Unpack the point-preserving lift chosen from the unique existence statement.
  exact Classical.choose_spec (ExistsUnique.exists (existsUnique_liftedGroupMul hp e))

/-- The canonical lifted multiplication is sent to multiplication in the base group by `p`. -/
theorem liftedGroupMul_lifts
    (z : H × H) :
    p (liftedGroupMul hp e z) = p z.1 * p z.2 :=
  (liftedGroupMul_spec hp e).2 z

/-- The canonical lifted multiplication sends `(e, e)` to `e`. -/
theorem liftedGroupMul_basepoint
    : liftedGroupMul hp e (e, e) = e :=
  (liftedGroupMul_spec hp e).1

/-- The chosen point `e` is a left identity for the canonical lifted multiplication. -/
-- Proof sketch: compare `x ↦ liftedGroupMul hp e (e, x)` with the identity map on `H`. Both
-- are lifts of `x ↦ p x` sending `e` to `e`, so uniqueness of lifts forces equality.
theorem liftedGroupMul_left_id
    (x : H) :
    liftedGroupMul hp e (e, x) = x := by
  let leftTranslate : C(H, H) :=
    { toFun := fun y ↦ liftedGroupMul hp e (e, y)
      continuous_toFun := by
        -- This map is the lifted multiplication restricted along `y ↦ (e, y)`.
        exact (liftedGroupMul hp e).continuous.comp (continuous_const.prodMk continuous_id) }
  have hcomp : p ∘ leftTranslate = p := by
    -- Both maps cover the same base map `y ↦ p y`.
    funext y
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    simpa [leftTranslate, he_one] using liftedGroupMul_lifts hp e (e, y)
  have hbase : leftTranslate e = e := by
    -- The two lifts agree at the chosen point over the identity.
    simpa [leftTranslate] using liftedGroupMul_basepoint hp e
  have heq : leftTranslate = ContinuousMap.id H := by
    exact coveringLiftExt hp leftTranslate (ContinuousMap.id H) hcomp hbase
  simpa [leftTranslate] using congrArg (fun f : C(H, H) ↦ f x) heq

/-- The chosen point `e` is a right identity for the canonical lifted multiplication. -/
-- Proof sketch: compare `x ↦ liftedGroupMul hp e (x, e)` with the identity map on `H`. Both
-- are lifts of `x ↦ p x` sending `e` to `e`, so uniqueness of lifts forces equality.
theorem liftedGroupMul_right_id
    (x : H) :
    liftedGroupMul hp e (x, e) = x := by
  let rightTranslate : C(H, H) :=
    { toFun := fun y ↦ liftedGroupMul hp e (y, e)
      continuous_toFun := by
        -- This map is the lifted multiplication restricted along `y ↦ (y, e)`.
        exact (liftedGroupMul hp e).continuous.comp (continuous_id.prodMk continuous_const) }
  have hcomp : p ∘ rightTranslate = p := by
    -- Both maps cover the same base map `y ↦ p y`.
    funext y
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    simpa [rightTranslate, he_one] using liftedGroupMul_lifts hp e (y, e)
  have hbase : rightTranslate e = e := by
    -- The two lifts agree at the chosen point over the identity.
    simpa [rightTranslate] using liftedGroupMul_basepoint hp e
  have heq : rightTranslate = ContinuousMap.id H := by
    exact coveringLiftExt hp rightTranslate (ContinuousMap.id H) hcomp hbase
  simpa [rightTranslate] using congrArg (fun f : C(H, H) ↦ f x) heq

/-- The canonical continuous lift of base multiplication is associative. -/
-- Proof sketch: compare the two continuous lifts of the base map
-- `fun ((x, y), z) ↦ p x * p y * p z` obtained from the two bracketings. They agree at
-- `(e, e, e)`, so uniqueness of lifts forces them to coincide everywhere.
theorem liftedGroupMul_assoc
    (x y z : H) :
    liftedGroupMul hp e (liftedGroupMul hp e (x, y), z) =
      liftedGroupMul hp e (x, liftedGroupMul hp e (y, z)) := by
  let leftAssoc : C((H × H) × H, H) :=
    { toFun := fun t ↦ liftedGroupMul hp e (liftedGroupMul hp e (t.1.1, t.1.2), t.2)
      continuous_toFun := by
        -- Compose the lifted multiplication with itself along the left-associated pairing map.
        have hleft : Continuous fun t : (H × H) × H ↦ (t.1.1, t.1.2) := by
          exact continuous_fst.fst.prodMk continuous_fst.snd
        have hpair : Continuous fun t : (H × H) × H ↦
            (liftedGroupMul hp e (t.1.1, t.1.2), t.2) := by
          exact ((liftedGroupMul hp e).continuous.comp hleft).prodMk continuous_snd
        exact (liftedGroupMul hp e).continuous.comp hpair }
  let rightAssoc : C((H × H) × H, H) :=
    { toFun := fun t ↦ liftedGroupMul hp e (t.1.1, liftedGroupMul hp e (t.1.2, t.2))
      continuous_toFun := by
        -- Compose the lifted multiplication with itself along the right-associated pairing map.
        have hright : Continuous fun t : (H × H) × H ↦ (t.1.2, t.2) := by
          exact continuous_fst.snd.prodMk continuous_snd
        have hpair : Continuous fun t : (H × H) × H ↦
            (t.1.1, liftedGroupMul hp e (t.1.2, t.2)) := by
          exact continuous_fst.fst.prodMk ((liftedGroupMul hp e).continuous.comp hright)
        exact (liftedGroupMul hp e).continuous.comp hpair }
  have hcomp : p ∘ leftAssoc = p ∘ rightAssoc := by
    -- Both lifts cover the same ternary multiplication map in `G`.
    funext t
    rcases t with ⟨⟨x', y'⟩, z'⟩
    simp [leftAssoc, rightAssoc, liftedGroupMul_lifts, mul_assoc]
  have hbase : leftAssoc ((e, e), e) = rightAssoc ((e, e), e) := by
    -- The two lifts agree at the chosen basepoint triple.
    simp [leftAssoc, rightAssoc, liftedGroupMul_basepoint hp e]
  have heq : leftAssoc = rightAssoc := by
    exact coveringLiftExt hp leftAssoc rightAssoc hcomp hbase
  simpa [leftAssoc, rightAssoc] using congrArg (fun f : C((H × H) × H, H) ↦ f ((x, y), z)) heq

omit [ConnectedSpace H] [LocallyPathConnectedSpace H] in
/-- A normalized inverse-loop equality at basepoint `1` implies the
original inverse-loop equality for the covering-space basepoint. -/
private theorem fromPathInvNormalization_eq
    {γ : Path (e : H) (e : H)} {_he_one : p e = 1}
    {hbase_inv : coveringBaseInv hp e = 1}
    {he_inv : p e = coveringBaseInv hp e}
    {he_inv_to_one : 1 = p e}
    (hmain :
      FundamentalGroup.fromPath (.mk (((γ.symm).map hp.continuous).cast
        he_inv_to_one he_inv_to_one)) =
        FundamentalGroup.fromPath (.mk ((γ.map (f := fun x ↦ (p x)⁻¹) (hp.continuous.inv)).cast
          hbase_inv.symm hbase_inv.symm))) :
    FundamentalGroup.fromPath (.mk (((γ.symm).map hp.continuous).cast
      he_inv.symm he_inv.symm)) =
      FundamentalGroup.fromPath (.mk (γ.map (f := fun x ↦ (p x)⁻¹) (hp.continuous.inv))) := by
  have hmainQ := congrArg (fun q : FundamentalGroup G (1 : G) ↦ q.toPath) hmain
  change Path.Homotopic.Quotient.mk (((γ.symm).map hp.continuous).cast
    he_inv_to_one he_inv_to_one) = Path.Homotopic.Quotient.mk
      ((γ.map (coveringBaseInv hp).continuous).cast hbase_inv.symm hbase_inv.symm) at hmainQ
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (((γ.symm).map hp.continuous).cast
    he_inv.symm he_inv.symm) =
      Path.Homotopic.Quotient.mk (γ.map (coveringBaseInv hp).continuous)
  have hcastQ := congrArg (fun q : Path.Homotopic.Quotient (1 : G) 1 ↦
    q.cast hbase_inv hbase_inv) hmainQ
  have hleft : hbase_inv.trans he_inv_to_one = he_inv.symm := Subsingleton.elim _ _
  have hcancel : hbase_inv.trans hbase_inv.symm = rfl := Subsingleton.elim _ _
  simpa only [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.cast_cast,
    hleft, hcancel, Path.Homotopic.Quotient.cast_rfl_rfl] using hcastQ

omit [ConnectedSpace H] [LocallyPathConnectedSpace H] in
/-- The image of the base inversion map on `π₁(H, e)` lands in the
covering subgroup determined by `p`. -/
private theorem coveringBaseInv_range_le
    (he_inv : p e = coveringBaseInv hp e) :
    (FundamentalGroup.map (coveringBaseInv hp) e).range ≤
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he_inv).range := by
  intro x hx
  rcases MonoidHom.mem_range.mp hx with ⟨γ, rfl⟩
  rcases γ with ⟨γ⟩
  change Path.Homotopic.Quotient (e : H) (e : H) at γ
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ =>
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    have hbase_inv : coveringBaseInv hp e = 1 := by
      change (p e)⁻¹ = 1
      rw [he_one, inv_one]
    have he_inv_to_one : 1 = p e := he_one.symm
    let δ : Path (1 : G) 1 := (γ.map hp.continuous).cast he_one.symm he_one.symm
    refine MonoidHom.mem_range.mpr ⟨FundamentalGroup.fromPath (.mk γ.symm), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    change
      FundamentalGroup.fromPath (.mk (((γ.symm).map hp.continuous).cast he_inv.symm he_inv.symm)) =
        FundamentalGroup.fromPath (.mk (γ.map (coveringBaseInv hp).continuous))
    apply fromPathInvNormalization_eq hp e (_he_one := he_one)
      (hbase_inv := hbase_inv) (he_inv := he_inv) (he_inv_to_one := he_inv_to_one)
    have hleft :
        (γ.map (coveringBaseInv hp).continuous).cast hbase_inv.symm hbase_inv.symm =
          δ.inv.cast inv_one.symm inv_one.symm := by
      ext t
      rfl
    have hright :
        ((γ.symm).map hp.continuous).cast he_inv_to_one he_inv_to_one = δ.symm := by
      ext t
      rfl
    change FundamentalGroup.fromPath (.mk (((γ.symm).map hp.continuous).cast
      he_inv_to_one he_inv_to_one)) = FundamentalGroup.fromPath
        (.mk ((γ.map (coveringBaseInv hp).continuous).cast hbase_inv.symm hbase_inv.symm))
    rw [hleft, hright]
    exact (FundamentalGroup.pointwiseInvLoopClass_eq_symm δ).symm

include hp in
/-- The inversion map of `G` has a unique continuous lift fixing `e`; the
inverse laws for the lifted multiplication are then forced by uniqueness. -/
-- Proof sketch: lift the inversion map `fun x ↦ (p x)⁻¹` through the covering, using `e` over
-- `1`, and then compare the left- and right-inverse identities by uniqueness of lifts.
theorem existsUnique_liftedGroupInv
    : ∃! inv : C(H, H), inv e = e ∧
        ∀ x : H, p (inv x) = (p x)⁻¹ := by
  have he_inv : p e = coveringBaseInv hp e := by
    -- The chosen point `e` lies over the identity, so inversion also fixes the basepoint.
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    simp [coveringBaseInv, he_one]
  -- Apply the covering lifting criterion to the base inversion map.
  rcases @IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le H G H
      _ _ _ p hp (PathConnectedSpace.of_locallyPathConnectedSpace (X := H)) _
      (f := coveringBaseInv hp) (a₀ := e) (e₀ := e)
      (he := he_inv) (le := coveringBaseInv_range_le hp e he_inv) with
    ⟨inv, hinv, huniq⟩
  refine ⟨inv, ?_, ?_⟩
  · refine ⟨hinv.1, ?_⟩
    intro x
    -- Read the lift equation pointwise.
    exact congrArg (fun f : H → G ↦ f x) hinv.2
  · intro inv' hinv'
    -- Any other point-preserving lift is equal by uniqueness in the lifting theorem.
    apply huniq
    refine ⟨hinv'.1, ?_⟩
    ext x
    exact hinv'.2 x

/-- The continuous lift of base inversion selected by fixing the chosen point `e` over the identity. -/
noncomputable def liftedGroupInv
    : C(H, H) :=
  Classical.choose (ExistsUnique.exists (existsUnique_liftedGroupInv hp e))

/-- The canonical lifted inverse is the unique lift fixing `e` and covering inversion in `G`. -/
-- Proof sketch: apply `Classical.choose_spec` to the unique-existence theorem for
-- `liftedGroupInv`.
theorem liftedGroupInv_spec
    : liftedGroupInv hp e e = e ∧
        ∀ x : H, p (liftedGroupInv hp e x) = (p x)⁻¹ := by
  -- Unpack the point-preserving lift chosen from the unique existence statement.
  exact Classical.choose_spec (ExistsUnique.exists (existsUnique_liftedGroupInv hp e))

/-- The canonical lifted inverse covers inversion in the base group. -/
theorem liftedGroupInv_lifts
    (x : H) :
    p (liftedGroupInv hp e x) = (p x)⁻¹ :=
  (liftedGroupInv_spec hp e).2 x

/-- The canonical lifted inverse fixes the chosen point `e`. -/
theorem liftedGroupInv_basepoint
    : liftedGroupInv hp e e = e :=
  (liftedGroupInv_spec hp e).1

/-- The canonical lifted inverse is a left inverse for the lifted multiplication. -/
-- Proof sketch: compare `x ↦ liftedGroupMul hp e (liftedGroupInv hp e x, x)` with the
-- constant map `e`. Both lift the constant map `1 : H → G` and agree at `e`.
theorem liftedGroupInv_left_inv
    (x : H) :
    liftedGroupMul hp e (liftedGroupInv hp e x, x) = e := by
  let leftInverseMap : C(H, H) :=
    { toFun := fun y ↦ liftedGroupMul hp e (liftedGroupInv hp e y, y)
      continuous_toFun := by
        -- Compose multiplication with the pair `(inv y, y)`.
        have hpair : Continuous fun y : H ↦ (liftedGroupInv hp e y, y) := by
          exact (liftedGroupInv hp e).continuous.prodMk continuous_id
        exact (liftedGroupMul hp e).continuous.comp hpair }
  let constE : C(H, H) :=
    { toFun := fun _ ↦ e
      continuous_toFun := continuous_const }
  have hcomp : p ∘ leftInverseMap = p ∘ constE := by
    -- Both lifts cover the constant map with value `1`.
    funext y
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    simp [leftInverseMap, constE, liftedGroupMul_lifts, liftedGroupInv_lifts, he_one]
  have hbase : leftInverseMap e = constE e := by
    -- They also agree at the chosen lift of `1`.
    simp [leftInverseMap, constE, liftedGroupMul_basepoint hp e, liftedGroupInv_basepoint hp e]
  have heq : leftInverseMap = constE := by
    exact coveringLiftExt hp leftInverseMap constE hcomp hbase
  simpa [leftInverseMap, constE] using congrArg (fun f : C(H, H) ↦ f x) heq

/-- The canonical lifted inverse is a right inverse for the lifted multiplication. -/
-- Proof sketch: compare `x ↦ liftedGroupMul hp e (x, liftedGroupInv hp e x)` with the
-- constant map `e`. Both lift the constant map `1 : H → G` and agree at `e`.
theorem liftedGroupInv_right_inv
    (x : H) :
    liftedGroupMul hp e (x, liftedGroupInv hp e x) = e := by
  let rightInverseMap : C(H, H) :=
    { toFun := fun y ↦ liftedGroupMul hp e (y, liftedGroupInv hp e y)
      continuous_toFun := by
        -- Compose multiplication with the pair `(y, inv y)`.
        have hpair : Continuous fun y : H ↦ (y, liftedGroupInv hp e y) := by
          exact continuous_id.prodMk (liftedGroupInv hp e).continuous
        exact (liftedGroupMul hp e).continuous.comp hpair }
  let constE : C(H, H) :=
    { toFun := fun _ ↦ e
      continuous_toFun := continuous_const }
  have hcomp : p ∘ rightInverseMap = p ∘ constE := by
    -- Both lifts cover the constant map with value `1`.
    funext y
    have he_one : p e = 1 := Set.mem_singleton_iff.mp e.2
    simp [rightInverseMap, constE, liftedGroupMul_lifts, liftedGroupInv_lifts, he_one]
  have hbase : rightInverseMap e = constE e := by
    -- They also agree at the chosen lift of `1`.
    simp [rightInverseMap, constE, liftedGroupMul_basepoint hp e, liftedGroupInv_basepoint hp e]
  have heq : rightInverseMap = constE := by
    exact coveringLiftExt hp rightInverseMap constE hcomp hbase
  simpa [rightInverseMap, constE] using congrArg (fun f : C(H, H) ↦ f x) heq

/-- The lifted multiplication and inverse define a group structure on
`H` with identity `e`. -/
@[reducible] noncomputable def liftedGroup
    : Group H where
  mul x y := liftedGroupMul hp e (x, y)
  mul_assoc x y z := liftedGroupMul_assoc hp e x y z
  one := e
  one_mul x := liftedGroupMul_left_id hp e x
  mul_one x := liftedGroupMul_right_id hp e x
  inv := liftedGroupInv hp e
  inv_mul_cancel x := liftedGroupInv_left_inv hp e x

/-- The lifted group structure is topological because the chosen
multiplication and inverse were constructed as continuous maps. -/
theorem liftedIsTopologicalGroup :
    @IsTopologicalGroup H _ (liftedGroup hp e) :=
  @IsTopologicalGroup.mk H _ (liftedGroup hp e)
    (@ContinuousMul.mk H _ (liftedGroup hp e).toMul (liftedGroupMul hp e).continuous)
    (@ContinuousInv.mk H _ (liftedGroup hp e).toInv (liftedGroupInv hp e).continuous)

/-- For the lifted group structure, the covering map is a continuous group homomorphism. -/
noncomputable def liftedCoveringHom :
    @ContinuousMonoidHom H G (liftedGroup hp e).toMonoid _ _ _ :=
  @ContinuousMonoidHom.mk H G (liftedGroup hp e).toMonoid _ _ _
    (@MonoidHom.mk H G (liftedGroup hp e).toMonoid.toMulOne _
      (@OneHom.mk H G (liftedGroup hp e).toOne _ p (Set.mem_singleton_iff.mp e.2))
      (fun x y ↦ liftedGroupMul_lifts hp e (x, y)))
    hp.continuous

/-- The canonical lifted covering homomorphism is the original underlying map `p`. -/
@[simp] theorem liftedCoveringHom_apply
    (x : H) :
    liftedCoveringHom hp e x = p x := rfl

end Group

section CommGroup

variable {H : Type u} {G : Type v}
  [TopologicalSpace H] [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [ConnectedSpace H] [LocallyPathConnectedSpace H]
  {p : H → G}

variable (hp : IsCoveringMap p) (e : p ⁻¹' ({1} : Set G))

/-- The swapped lifted multiplication covers the same base
multiplication map when the base group is commutative. -/
private theorem swappedLiftedGroupMul_lifts
    (z : H × H) :
    p (({ toFun := fun w : H × H ↦ liftedGroupMul hp e (w.2, w.1)
          continuous_toFun :=
            (liftedGroupMul hp e).continuous.comp (continuous_snd.prodMk continuous_fst) } :
        C(H × H, H)) z) =
      p z.1 * p z.2 := by
  -- Swapping the arguments only changes the order of multiplication in the abelian base group.
  simpa [mul_comm] using liftedGroupMul_lifts hp e (z.2, z.1)

/-- If the base topological group `G` is abelian, then the canonical lifted
multiplication on `H` is commutative, so `H` is abelian as well. -/
-- Proof sketch: compare the two continuous lifts of the commutative base multiplication
-- `fun z : H × H ↦ p z.1 * p z.2`, namely `liftedGroupMul hp e` and
-- `fun z ↦ liftedGroupMul hp e (z.2, z.1)`. In the commutative base group they cover the same map
-- and both send `(e, e)` to `e`, so uniqueness forces them to agree.
theorem liftedGroupMul_comm
    (x y : H) :
    liftedGroupMul hp e (x, y) =
      liftedGroupMul hp e (y, x) := by
  let swapMul : C(H × H, H) :=
    { toFun := fun z ↦ liftedGroupMul hp e (z.2, z.1)
      continuous_toFun := (liftedGroupMul hp e).continuous.comp (continuous_snd.prodMk continuous_fst) }
  have hcomp : p ∘ swapMul = p ∘ liftedGroupMul hp e := by
    -- Both maps cover the same base multiplication map because `G` is commutative.
    funext z
    calc
      p (swapMul z) = p z.1 * p z.2 := by
        simpa [swapMul] using swappedLiftedGroupMul_lifts hp e z
      _ = p (liftedGroupMul hp e z) := by
        symm
        exact liftedGroupMul_lifts hp e z
  have hbase : swapMul (e, e) = liftedGroupMul hp e (e, e) := by
    -- The two lifts agree at the chosen point over the identity.
    simp [swapMul, liftedGroupMul_basepoint hp e]
  have heq : swapMul = liftedGroupMul hp e := by
    -- Uniqueness of lifts on the preconnected product domain forces equality.
    exact coveringLiftExt hp swapMul (liftedGroupMul hp e) hcomp hbase
  simpa [swapMul] using congrArg (fun f : C(H × H, H) ↦ f (x, y)) heq.symm

/-- If the base group is commutative, the lifted group structure upgrades to a commutative group. -/
@[reducible] noncomputable def liftedCommGroup :
    CommGroup H :=
  { liftedGroup hp e with
    mul_comm := liftedGroupMul_comm hp e }

end CommGroup

end IsCoveringMap

end
