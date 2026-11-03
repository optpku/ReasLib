/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

/-!
# Base change of restriction of scalars

The canonical identification `Res_{Z'/B'}(X') ≅ B' ×_B Res_{Z/B}(X)` of fppf
sheaves, where `Z' = B' ×_B Z` and `X' = B' ×_B X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

variable {S : Scheme.{u}} {X Z B B' : AlgebraicSpace S}

private theorem mapX_condition (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) :
    pullback.fst h (f ≫ g) ≫ h = (pullback.snd h (f ≫ g) ≫ f) ≫ g :=
  by
    simpa only [Category.assoc] using (pullback.condition (f := h) (g := f ≫ g))

/-- The induced morphism `B' ×_B X ⟶ B' ×_B Z` over `B'` and `Z`. -/
def mapX (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) :
    pullback h (f ≫ g) ⟶ pullback h g :=
  pullback.lift (pullback.fst h (f ≫ g)) (pullback.snd h (f ≫ g) ≫ f)
    (by exact mapX_condition f g h)

/-- `mapX` commutes with the projections to `B'`. -/
theorem mapX_fst (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) :
    mapX f g h ≫ pullback.fst h g = pullback.fst h (f ≫ g) :=
  by
    unfold mapX
    exact pullback.lift_fst _ _ _

/-- `mapX` commutes with the projections to `Z` via `f`. -/
theorem mapX_snd (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) :
    mapX f g h ≫ pullback.snd h g = pullback.snd h (f ≫ g) ≫ f :=
  by
    unfold mapX
    exact pullback.lift_snd _ _ _

/-- The induced morphism satisfies both projection identities over `B'` and `Z`. -/
theorem mapX_spec (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) :
    mapX f g h ≫ pullback.fst h g = pullback.fst h (f ≫ g) ∧
      mapX f g h ≫ pullback.snd h g = pullback.snd h (f ≫ g) ≫ f :=
  by
    exact ⟨mapX_fst f g h, mapX_snd f g h⟩

/-- The canonical isomorphism `T ×_{B'} (B' ×_B Z) ≅ T ×_B Z` obtained by
pasting fibre-product squares. -/
def fiberIso (h : B' ⟶ B) (g : Z ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    fiber (pullback.fst h g) a' ≅ fiber g (a' ≫ h) :=
  fiberPullbackIso (pullback.fst h g) a' ≪≫
    pullbackRightPullbackFstIso h g a' ≪≫
    (fiberPullbackIso g (a' ≫ h)).symm

/-- `fiberIso` identifies the projections to the test scheme. -/
theorem fiberIso_fst (h : B' ⟶ B) (g : Z ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    (fiberIso h g a').hom ≫ fiberFst g (a' ≫ h) =
      fiberFst (pullback.fst h g) a' :=
  by
    simp [fiberIso, Category.assoc, fiberPullbackIso_inv_fst,
      fiberPullbackIso_hom_fst]

/-- `fiberIso` identifies the projections to `Z`. -/
theorem fiberIso_snd (h : B' ⟶ B) (g : Z ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    (fiberIso h g a').hom ≫ fiberSnd g (a' ≫ h) =
      fiberSnd (pullback.fst h g) a' ≫ pullback.snd h g :=
  by
    simp only [fiberIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      fiberPullbackIso_inv_snd, pullbackRightPullbackFstIso_hom_snd]
    rw [← Category.assoc, fiberPullbackIso_hom_snd]

private theorem fiber_condition (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) :
    fiberFst g a ≫ a = fiberSnd g a ≫ g := by
  rw [← fiberPullbackIso_hom_fst g a, Category.assoc, pullback.condition,
    ← Category.assoc, fiberPullbackIso_hom_snd]

private theorem fiber_transport_snd (g : Z ⟶ B) {T : Over S}
    {a b : ofOver T ⟶ B} (hab : a = b) :
    eqToHom (congrArg (fiber g) hab) ≫ fiberSnd g b = fiberSnd g a := by
  cases hab
  simp

private theorem fiber_transport_fst (g : Z ⟶ B) {T : Over S}
    {a b : ofOver T ⟶ B} (hab : a = b) :
    eqToHom (congrArg (fiber g) hab) ≫ fiberFst g b = fiberFst g a := by
  cases hab
  simp

private theorem fiber_transport_lift (g : Z ⟶ B) {T : Over S}
    {a b : ofOver T ⟶ B} (hab : a = b) (l : fiber g b ⟶ X) :
    hab ▸ (eqToHom (congrArg (fiber g) hab) ≫ l) = l := by
  cases hab
  simp

private theorem fiber_hom_ext (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B)
    {W : AlgebraicSpace S} {k l : W ⟶ fiber g a}
    (hfst : k ≫ fiberFst g a = l ≫ fiberFst g a)
    (hsnd : k ≫ fiberSnd g a = l ≫ fiberSnd g a) : k = l := by
  apply (cancel_mono (fiberPullbackIso g a).hom).1
  apply pullback.hom_ext
  · simpa only [Category.assoc, fiberPullbackIso_hom_fst] using hfst
  · simpa only [Category.assoc, fiberPullbackIso_hom_snd] using hsnd

private theorem inv_naturality {W W' V V' : AlgebraicSpace S}
    (i : W ≅ W') (j : V ≅ V') {a : W ⟶ V} {b : W' ⟶ V'}
    (ha : a ≫ j.hom = i.hom ≫ b) : i.inv ≫ a = b ≫ j.inv := by
  apply (cancel_epi i.hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem pair_ext {f : X ⟶ Z} {g : Z ⟶ B} {T : Over S}
    {p q : Pair f g T} (hbase : p.base = q.base)
    (hlift : Eq.ndrec (motive := fun a : ofOver T ⟶ B => fiber g a ⟶ X)
      p.lift hbase = q.lift) : p = q := by
  rcases p with ⟨a, b, hb⟩
  rcases q with ⟨a', b', hb'⟩
  cases hbase
  cases hlift
  rfl

private theorem pairMap_overZ (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (mapX f g h) (pullback.fst h g) T) :
    ((fiberIso h g p.base).inv ≫ p.lift ≫ pullback.snd h (f ≫ g)) ≫ f =
      fiberSnd g (p.base ≫ h) :=
  by
    apply (cancel_epi (fiberIso h g p.base).hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← mapX_snd, ← Category.assoc]
    erw [p.overZ]
    exact (fiberIso_snd h g p.base).symm

/-- The forward transformation sends a pair over `B'` to the pair over `B`
with base `a' ≫ h` and lift transported along `fiberIso`. -/
def pairMap (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (mapX f g h) (pullback.fst h g) T) : Pair f g T :=
  Pair.of (p.base ≫ h)
    ((fiberIso h g p.base).inv ≫ p.lift ≫ pullback.snd h (f ≫ g))
    (by exact pairMap_overZ f g h p)

private theorem pairMap_base (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (mapX f g h) (pullback.fst h g) T) :
    (pairMap f g h p).base = p.base ≫ h := rfl

private theorem pairMap_lift (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (mapX f g h) (pullback.fst h g) T) :
    (pairMap f g h p).lift =
      (fiberIso h g p.base).inv ≫ p.lift ≫ pullback.snd h (f ≫ g) := rfl

private theorem pairInv_condition (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    {T : Over S} (a' : ofOver T ⟶ B') (q : Pair f g T) (hq : a' ≫ h = q.base) :
    (fiberFst (pullback.fst h g) a' ≫ a') ≫ h =
      ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.lift)) ≫
        (f ≫ g) :=
  by
    calc
      (fiberFst (pullback.fst h g) a' ≫ a') ≫ h =
          (fiberIso h g a').hom ≫ (fiberFst g (a' ≫ h) ≫ (a' ≫ h)) := by
        rw [← Category.assoc (fiberIso h g a').hom, fiberIso_fst]
        simp only [Category.assoc]
      _ = (fiberIso h g a').hom ≫ (fiberSnd g (a' ≫ h) ≫ g) := by
        rw [fiber_condition]
      _ = ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.lift)) ≫
          (f ≫ g) := by
        simp only [Category.assoc]
        erw [reassoc_of% q.overZ, ← Category.assoc (eqToHom _), fiber_transport_snd g hq]

private def pairInvLift (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : Pair f g T) (hq : a' ≫ h = q.base) :
    fiber (pullback.fst h g) a' ⟶ pullback h (f ≫ g) :=
  pullback.lift (fiberFst (pullback.fst h g) a' ≫ a')
    ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.lift))
    (pairInv_condition f g h a' q hq)

private theorem pairInv_overZ (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : Pair f g T) (hq : a' ≫ h = q.base) :
    pairInvLift f g h a' q hq ≫ mapX f g h = fiberSnd (pullback.fst h g) a' :=
  by
    apply pullback.hom_ext
    · show (pairInvLift f g h a' q hq ≫ mapX f g h) ≫ pullback.fst h g =
        fiberSnd (pullback.fst h g) a' ≫ pullback.fst h g
      rw [Category.assoc, mapX_fst, pairInvLift, pullback.lift_fst]
      exact fiber_condition (pullback.fst h g) a'
    · show (pairInvLift f g h a' q hq ≫ mapX f g h) ≫ pullback.snd h g =
        fiberSnd (pullback.fst h g) a' ≫ pullback.snd h g
      rw [Category.assoc, mapX_snd, ← Category.assoc, pairInvLift, pullback.lift_snd]
      simp only [Category.assoc]
      erw [q.overZ, fiber_transport_snd g hq, fiberIso_snd]

/-- The inverse transformation reconstructs a pair over `B'` from a `B'`-point
and a compatible restriction-of-scalars pair over `B`. -/
def pairInv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : Pair f g T) (hq : a' ≫ h = q.base) :
    Pair (mapX f g h) (pullback.fst h g) T :=
  Pair.of a'
    (pullback.lift (fiberFst (pullback.fst h g) a' ≫ a')
      ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.lift))
      (by exact pairInv_condition f g h a' q hq))
    (by exact pairInv_overZ f g h a' q hq)

private theorem pairInv_lift (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : Pair f g T) (hq : a' ≫ h = q.base) :
    (pairInv f g h a' q hq).lift = pairInvLift f g h a' q hq := rfl

private theorem pairEquiv_left_inv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    (T : Over S) :
    Function.LeftInverse
      (fun (p : { p : (ofOver T ⟶ B') × Pair f g T // p.1 ≫ h = p.2.base }) ↦
        pairInv f g h p.1.1 p.1.2 p.2)
      (fun (p : Pair (mapX f g h) (pullback.fst h g) T) ↦
        (⟨⟨p.base, pairMap f g h p⟩, rfl⟩ :
          { p : (ofOver T ⟶ B') × Pair f g T // p.1 ≫ h = p.2.base })) :=
  by
    intro p
    refine pair_ext (p := pairInv f g h p.base (pairMap f g h p) rfl) (q := p) rfl ?_
    change (pairInv f g h p.base (pairMap f g h p) rfl).lift = p.lift
    rw [pairInv_lift]
    apply pullback.hom_ext
    · show _ ≫ pullback.fst h (f ≫ g) = p.lift ≫ pullback.fst h (f ≫ g)
      rw [pairInvLift]
      erw [pullback.lift_fst]
      rw [← mapX_fst f g h, ← Category.assoc]
      erw [p.overZ]
      exact fiber_condition (pullback.fst h g) p.base
    · show _ ≫ pullback.snd h (f ≫ g) = p.lift ≫ pullback.snd h (f ≫ g)
      rw [pairInvLift]
      erw [pullback.lift_snd]
      change (fiberIso h g p.base).hom ≫ (fiberIso h g p.base).inv ≫
        (p.lift ≫ pullback.snd h (f ≫ g)) = p.lift ≫ pullback.snd h (f ≫ g)
      exact Iso.hom_inv_id_assoc _ _

private theorem pairEquiv_right_inv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    (T : Over S) :
    Function.RightInverse
      (fun (p : { p : (ofOver T ⟶ B') × Pair f g T // p.1 ≫ h = p.2.base }) ↦
        pairInv f g h p.1.1 p.1.2 p.2)
      (fun (p : Pair (mapX f g h) (pullback.fst h g) T) ↦
        (⟨⟨p.base, pairMap f g h p⟩, rfl⟩ :
          { p : (ofOver T ⟶ B') × Pair f g T // p.1 ≫ h = p.2.base })) :=
  by
    rintro ⟨⟨a', q⟩, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · refine pair_ext (p := pairMap f g h (pairInv f g h a' q hq)) (q := q) hq ?_
      have hlift : (pairMap f g h (pairInv f g h a' q hq)).lift =
          eqToHom (congrArg (fiber g) hq) ≫ q.lift := by
        change (fiberIso h g a').inv ≫ (pairInv f g h a' q hq).lift ≫
          pullback.snd h (f ≫ g) = _
        rw [pairInv_lift]
        simp [pairInvLift, pullback.lift_snd]
      rw [hlift]
      exact fiber_transport_lift g hq q.lift

/-- Pairs over the base change correspond to compatible pairs of a `B'`-point
and a restriction-of-scalars point over `B`. -/
def pairEquiv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) (T : Over S) :
    Pair (mapX f g h) (pullback.fst h g) T ≃
      { p : (ofOver T ⟶ B') × Pair f g T // p.1 ≫ h = p.2.base } where
  toFun p := ⟨⟨p.base, pairMap f g h p⟩, rfl⟩
  invFun p := pairInv f g h p.1.1 p.1.2 p.2
  left_inv := by exact pairEquiv_left_inv f g h T
  right_inv := by exact pairEquiv_right_inv f g h T

/-- `pairEquiv` sends a pair to its `B'`-point together with `pairMap`. -/
theorem pairEquiv_apply (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : Pair (mapX f g h) (pullback.fst h g) T) :
    (pairEquiv f g h T p).1 = ⟨p.base, pairMap f g h p⟩ :=
  rfl

/-- The inverse of `pairEquiv` is `pairInv` on a compatible pair of points. -/
theorem pairEquiv_symm_apply (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : (ofOver T ⟶ B') × Pair f g T) (hp : p.1 ≫ h = p.2.base) :
    (pairEquiv f g h T).symm ⟨p, hp⟩ = pairInv f g h p.1 p.2 hp :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
