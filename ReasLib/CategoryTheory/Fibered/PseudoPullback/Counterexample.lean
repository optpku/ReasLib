/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# A two-arrow pseudo-pullback counterexample

This leaf owns a compact concrete cospan for comparing an ordinary categorical pullback with
the explicit pseudo-pullback in `Cat/C`.  The two constructions have respectively two and one
objects, so they are not equivalent categories.  The example is deliberately fixed at the
two-element group: it is a reusable regression fixture for the difference between an
iso-comma construction and a based pseudo-pullback, rather than a second general pullback API.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.BasedCategory
open scoped CategoricalPullback

namespace CategoryTheory
namespace BasedCategory.PseudoPullback
namespace TwoArrowCounterexample

/- Data audit: `pointToBase`, `pointLift`, `identityLift`, and `ordinaryPullbackPoint` are
`sorryAx`-free. The `sorryAx` footprint of `basedPullbackPoint` comes from existing upstream
Prop fields in `toBase`, the induced fibre functor, and the pseudo-pullback category laws.
Its object, functor, and identity-comparison payloads remain explicit. -/

/-- The two-element group whose one-object category realizes the comparison groupoid. -/
abbrev TwoArrowGroup := Multiplicative (ZMod 2)

/-- The canonical one-object groupoid with two arrows. -/
abbrev TwoArrowGroupoid := SingleObj TwoArrowGroup

/-- The canonical one-object discrete category used for both legs of the cospan. -/
abbrev OnePointCategory := Discrete PUnit

/-- The unique object of `TwoArrowGroupoid`. -/
def baseObject : TwoArrowGroupoid :=
  SingleObj.star TwoArrowGroup

/-- The unique functor from `OnePointCategory` to `TwoArrowGroupoid`. -/
@[stacks 0H2D "one-point leg of the two-arrow counterexample"]
def pointToBase : OnePointCategory ⥤ TwoArrowGroupoid :=
  Functor.fromPUnit baseObject

/-- The one-point category regarded as an object of `Cat/TwoArrowGroupoid`. -/
def pointOverBase : BasedCategory TwoArrowGroupoid :=
  BasedCategory.ofFunctor pointToBase

/-- The unique object of `OnePointCategory`. -/
def pointObject : OnePointCategory :=
  Discrete.mk PUnit.unit

/-- The unique point is sent to the unique base object. -/
theorem pointToBase_obj :
    pointOverBase.p.obj pointObject = baseObject := by
  rfl

/-- The identity functor fixes the unique base object. -/
theorem baseIdentity_obj :
    (𝟭 TwoArrowGroupoid).obj baseObject = baseObject := by
  rfl

/-- The canonical lift of the point object to the fibre over `baseObject`. -/
def pointLift : Functor.Fiber pointOverBase.p baseObject :=
  Functor.Fiber.mk pointToBase_obj

/-- The canonical lift of `baseObject` through its identity functor. -/
def identityLift : Functor.Fiber (𝟭 TwoArrowGroupoid) baseObject :=
  Functor.Fiber.mk baseIdentity_obj

/-- The object of the ordinary categorical pullback whose comparison is the chosen group
element. -/
@[stacks 0H2D "ordinary pullback point with arbitrary comparison arrow"]
noncomputable def ordinaryPullbackPoint
    (g : TwoArrowGroup) : pointToBase ⊡ pointToBase where
  fst := pointObject
  snd := pointObject
  iso := asIso g

/-- Every arrow of the two-arrow group occurs as the comparison isomorphism of an object of the
ordinary categorical pullback. -/
@[stacks 0H2D "arbitrary comparison arrows in the categorical pullback"]
theorem ordinaryPullbackPoint_iso_hom
    (g : TwoArrowGroup) :
    (ordinaryPullbackPoint g).iso.hom = g := by
  rfl

/-- Objects of the ordinary pullback are determined by their comparison arrows. -/
private theorem ordinaryPullback_ext {P Q : pointToBase ⊡ pointToBase}
    (h : P.iso.hom = Q.iso.hom) : P = Q := by
  rcases P with ⟨x, y, i⟩
  rcases Q with ⟨x', y', i'⟩
  obtain rfl : x' = x := Subsingleton.elim _ _
  obtain rfl : y' = y := Subsingleton.elim _ _
  have hi : i = i' := Iso.ext h
  cases hi
  rfl

/-- The ordinary categorical pullback of the one-point category with itself over the two-arrow
groupoid is discrete. -/
@[stacks 0H2D "ordinary categorical pullback is discrete"]
instance ordinaryPullbackIsDiscrete : IsDiscrete (pointToBase ⊡ pointToBase) where
  subsingleton _ _ := ⟨fun f g ↦
    CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  eq_of_hom f := by
    apply ordinaryPullback_ext
    simpa [pointToBase, SingleObj.comp_as_mul, SingleObj.id_as_one] using f.w.symm

/-- The ordinary categorical pullback has exactly two objects. -/
@[stacks 0H2D "ordinary categorical pullback has two objects"]
theorem ordinaryPullbackNatCard :
    Nat.card (pointToBase ⊡ pointToBase) = 2 := by
  let e : (pointToBase ⊡ pointToBase) ≃ TwoArrowGroup :=
    { toFun := fun P ↦ P.iso.hom
      invFun := ordinaryPullbackPoint
      left_inv := fun P ↦ ordinaryPullback_ext rfl
      right_inv := fun _ ↦ rfl }
  calc
    Nat.card (pointToBase ⊡ pointToBase) = Nat.card TwoArrowGroup := Nat.card_congr e
    _ = 2 := Nat.card_zmod 2

end TwoArrowCounterexample
end BasedCategory.PseudoPullback
end CategoryTheory
