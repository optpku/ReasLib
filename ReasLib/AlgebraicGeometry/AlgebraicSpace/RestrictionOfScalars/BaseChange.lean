/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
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
    {p q : RestrictScalars.Pair.over f g T} (hbase : p.a = q.a)
    (hlift : Eq.ndrec (motive := fun a : ofOver T ⟶ B => fiber g a ⟶ X)
      p.b hbase = q.b) : p = q := by
  rcases p with ⟨a, b, hb⟩
  rcases q with ⟨a', b', hb'⟩
  cases hbase
  cases hlift
  rfl

private theorem pairMap_overZ (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) :
    ((fiberIso h g p.a).inv ≫ p.b ≫ pullback.snd h (f ≫ g)) ≫ f =
      fiberSnd g (p.a ≫ h) :=
  by
    apply (cancel_epi (fiberIso h g p.a).hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    refine Eq.trans ?_ (fiberIso_snd (T := T) h g p.a).symm
    change (p.b ≫ pullback.snd h (f ≫ g)) ≫ f =
      pullback.snd p.a (pullback.fst h g) ≫ pullback.snd h g
    calc
      (p.b ≫ pullback.snd h (f ≫ g)) ≫ f =
          p.b ≫ (pullback.snd h (f ≫ g) ≫ f) := Category.assoc _ _ _
      _ = p.b ≫ (mapX f g h ≫ pullback.snd h g) :=
        congrArg (fun k : pullback h (f ≫ g) ⟶ Z => p.b ≫ k) (mapX_snd f g h).symm
      _ = (p.b ≫ mapX f g h) ≫ pullback.snd h g := (Category.assoc _ _ _).symm
      _ = pullback.snd p.a (pullback.fst h g) ≫ pullback.snd h g :=
        congrArg (fun k : pullback p.a (pullback.fst h g) ⟶ pullback h g =>
          k ≫ pullback.snd h g) p.overZ

/-- The forward transformation sends a pair over `B'` to the pair over `B`
with base `a' ≫ h` and lift transported along `fiberIso`. -/
def pairMap (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) : RestrictScalars.Pair.over f g T :=
  RestrictScalars.Pair.of (p.a ≫ h)
    ((fiberIso h g p.a).inv ≫ p.b ≫ pullback.snd h (f ≫ g))
    (by exact pairMap_overZ f g h p)

private theorem pairMap_base (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) :
    (pairMap f g h p).a = p.a ≫ h := rfl

private theorem pairMap_lift (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) :
    (pairMap f g h p).b =
      (fiberIso h g p.a).inv ≫ p.b ≫ pullback.snd h (f ≫ g) := rfl

private theorem pairInv_comp_f (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    {T : Over S} (a' : ofOver T ⟶ B') (q : RestrictScalars.Pair.over f g T) (hq : a' ≫ h = q.a) :
    ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.b)) ≫ f =
      (fiberIso h g a').hom ≫ fiberSnd g (a' ≫ h) := by
  have hover : (eqToHom (congrArg (fiber g) hq) ≫ q.b) ≫ f =
      fiberSnd g (a' ≫ h) := by
    calc
      _ = eqToHom (congrArg (fiber g) hq) ≫ (q.b ≫ f) := Category.assoc _ _ _
      _ = eqToHom (congrArg (fiber g) hq) ≫ fiberSnd g q.a :=
        congrArg (fun k : fiber g q.a ⟶ Z => eqToHom (congrArg (fiber g) hq) ≫ k)
          q.overZ
      _ = _ := fiber_transport_snd g hq
  exact (Category.assoc _ _ _).trans
    (congrArg (fun k : fiber g (a' ≫ h) ⟶ Z => (fiberIso h g a').hom ≫ k) hover)

private theorem pairInv_condition (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    {T : Over S} (a' : ofOver T ⟶ B') (q : RestrictScalars.Pair.over f g T) (hq : a' ≫ h = q.a) :
    (fiberFst (pullback.fst h g) a' ≫ a') ≫ h =
      ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.b)) ≫
        (f ≫ g) :=
  by
    calc
      (fiberFst (pullback.fst h g) a' ≫ a') ≫ h =
          (fiberIso h g a').hom ≫ (fiberFst g (a' ≫ h) ≫ (a' ≫ h)) := by
        rw [← Category.assoc (fiberIso h g a').hom, fiberIso_fst]
        simp only [Category.assoc]
      _ = (fiberIso h g a').hom ≫ (fiberSnd g (a' ≫ h) ≫ g) := by
        rw [fiber_condition]
      _ = ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.b)) ≫
          (f ≫ g) := by
        calc
          _ = ((fiberIso h g a').hom ≫ fiberSnd g (a' ≫ h)) ≫ g :=
            (Category.assoc _ _ _).symm
          _ = (((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.b)) ≫ f) ≫ g :=
            congrArg (fun k : fiber (pullback.fst h g) a' ⟶ Z => k ≫ g)
              (pairInv_comp_f f g h a' q hq).symm
          _ = _ := Category.assoc _ _ _

private def pairInvLift (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : RestrictScalars.Pair.over f g T) (hq : a' ≫ h = q.a) :
    fiber (pullback.fst h g) a' ⟶ pullback h (f ≫ g) :=
  pullback.lift (fiberFst (pullback.fst h g) a' ≫ a')
    ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.b))
    (pairInv_condition f g h a' q hq)

private theorem pairInv_overZ (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : RestrictScalars.Pair.over f g T) (hq : a' ≫ h = q.a) :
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
      exact (pairInv_comp_f f g h a' q hq).trans (fiberIso_snd h g a')

/-- The inverse transformation reconstructs a pair over `B'` from a `B'`-point
and a compatible restriction-of-scalars pair over `B`. -/
def pairInv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : RestrictScalars.Pair.over f g T) (hq : a' ≫ h = q.a) :
    RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T :=
  RestrictScalars.Pair.of a'
    (pullback.lift (fiberFst (pullback.fst h g) a' ≫ a')
      ((fiberIso h g a').hom ≫ (eqToHom (congrArg (fiber g) hq) ≫ q.b))
      (by exact pairInv_condition f g h a' q hq))
    (by exact pairInv_overZ f g h a' q hq)

private theorem pairInv_lift (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (a' : ofOver T ⟶ B') (q : RestrictScalars.Pair.over f g T) (hq : a' ≫ h = q.a) :
    (pairInv f g h a' q hq).b = pairInvLift f g h a' q hq := rfl

private theorem pairEquiv_left_inv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    (T : Over S) :
    Function.LeftInverse
      (fun (p : { p : (ofOver T ⟶ B') × RestrictScalars.Pair.over f g T // p.1 ≫ h = p.2.a }) ↦
        pairInv f g h p.1.1 p.1.2 p.2)
      (fun (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) ↦
        (⟨⟨p.a, pairMap f g h p⟩, rfl⟩ :
          { p : (ofOver T ⟶ B') × RestrictScalars.Pair.over f g T // p.1 ≫ h = p.2.a })) :=
  by
    intro p
    refine pair_ext (p := pairInv f g h p.a (pairMap f g h p) rfl) (q := p) rfl ?_
    have hq : p.a ≫ h = (pairMap f g h p).a := (pairMap_base f g h p).symm
    change pairInvLift f g h p.a (pairMap f g h p) hq = p.b
    refine pullback.hom_ext (W := fiber (pullback.fst h g) p.a) ?_ ?_
    · refine Eq.trans ?_ (Eq.trans (fiber_condition (T := T) (pullback.fst h g) p.a) ?_)
      · exact pullback.lift_fst _ _ _
      · change pullback.snd p.a (pullback.fst h g) ≫ pullback.fst h g =
          p.b ≫ pullback.fst h (f ≫ g)
        calc
          pullback.snd p.a (pullback.fst h g) ≫ pullback.fst h g =
              (p.b ≫ mapX f g h) ≫ pullback.fst h g :=
            congrArg (fun k : pullback p.a (pullback.fst h g) ⟶ pullback h g =>
              k ≫ pullback.fst h g) p.overZ.symm
          _ = p.b ≫ (mapX f g h ≫ pullback.fst h g) := Category.assoc _ _ _
          _ = p.b ≫ pullback.fst h (f ≫ g) :=
            congrArg (fun k : pullback h (f ≫ g) ⟶ B' => p.b ≫ k) (mapX_fst f g h)
    · calc
        _ = (fiberIso h g p.a).hom ≫
            (eqToHom (congrArg (fiber g) hq) ≫ (pairMap f g h p).b) :=
          pullback.lift_snd _ _ _
        _ = _ := by
          change (fiberIso h g p.a).hom ≫
            (𝟙 (fiber g (p.a ≫ h)) ≫
              ((fiberIso h g p.a).inv ≫ p.b ≫ pullback.snd h (f ≫ g))) = _
          simp only [Category.id_comp, Iso.hom_inv_id_assoc]

private theorem pairEquiv_right_inv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B)
    (T : Over S) :
    Function.RightInverse
      (fun (p : { p : (ofOver T ⟶ B') × RestrictScalars.Pair.over f g T // p.1 ≫ h = p.2.a }) ↦
        pairInv f g h p.1.1 p.1.2 p.2)
      (fun (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) ↦
        (⟨⟨p.a, pairMap f g h p⟩, rfl⟩ :
          { p : (ofOver T ⟶ B') × RestrictScalars.Pair.over f g T // p.1 ≫ h = p.2.a })) :=
  by
    rintro ⟨⟨a', q⟩, hq⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · refine pair_ext (p := pairMap f g h (pairInv f g h a' q hq)) (q := q) hq ?_
      have hlift : (pairMap f g h (pairInv f g h a' q hq)).b =
          eqToHom (congrArg (fiber g) hq) ≫ q.b := by
        change (fiberIso h g a').inv ≫ (pairInv f g h a' q hq).b ≫
          pullback.snd h (f ≫ g) = _
        rw [pairInv_lift]
        simp [pairInvLift, pullback.lift_snd]
      rw [hlift]
      exact fiber_transport_lift g hq q.b

/-- Pairs over the base change correspond to compatible pairs of a `B'`-point
and a restriction-of-scalars point over `B`. -/
def pairEquiv (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) (T : Over S) :
    RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T ≃
      { p : (ofOver T ⟶ B') × RestrictScalars.Pair.over f g T // p.1 ≫ h = p.2.a } where
  toFun p := ⟨⟨p.a, pairMap f g h p⟩, rfl⟩
  invFun p := pairInv f g h p.1.1 p.1.2 p.2
  left_inv := by exact pairEquiv_left_inv f g h T
  right_inv := by exact pairEquiv_right_inv f g h T

/-- `pairEquiv` sends a pair to its `B'`-point together with `pairMap`. -/
theorem pairEquiv_apply (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : RestrictScalars.Pair.over (mapX f g h) (pullback.fst h g) T) :
    (pairEquiv f g h T p).1 = ⟨p.a, pairMap f g h p⟩ :=
  rfl

/-- The inverse of `pairEquiv` is `pairInv` on a compatible pair of points. -/
theorem pairEquiv_symm_apply (f : X ⟶ Z) (g : Z ⟶ B) (h : B' ⟶ B) {T : Over S}
    (p : (ofOver T ⟶ B') × RestrictScalars.Pair.over f g T) (hp : p.1 ≫ h = p.2.a) :
    (pairEquiv f g h T).symm ⟨p, hp⟩ = pairInv f g h p.1 p.2 hp :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
