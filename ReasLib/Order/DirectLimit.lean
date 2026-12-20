/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Category.Preord
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ordered direct limits

Mathlib's `DirectLimit` supplies the quotient carrier of a directed system of types.  This file
adds the order-theoretic layer for systems whose transition maps are order embeddings, keeping the
carrier and its quotient API in Mathlib while exposing a bundled preorder and canonical inclusions.
-/

@[expose] public section

universe d r

namespace DirectLimit

variable {ι : Type d} [Preorder ι] [IsDirectedOrder ι]
variable {F : ι → Type r} [∀ i, Preorder (F i)]

/-- A semantic witness that two direct-limit representatives can be compared after moving to one
common later stage.  This is concrete data, rather than an existential proposition, so descended
constructions can choose a comparison without depending on a deferred proof theorem. -/
structure CommonStage (f : ∀ i j : ι, i ≤ j → F i ↪o F j)
    [DirectedSystem F (fun i j h => f i j h)]
    (x y : DirectLimit F (fun i j h => f i j h)) where
  /-- A common later stage for the two quotient representatives. -/
  stage : ι
  /-- The chosen representative of the left quotient point maps to `stage`. -/
  left_le : x.out.1 ≤ stage
  /-- The chosen representative of the right quotient point maps to `stage`. -/
  right_le : y.out.1 ≤ stage
  /-- The resulting comparison in the common stage. -/
  map_le : f _ _ left_le x.out.2 ≤ f _ _ right_le y.out.2

/-- Select the concrete common-stage data carried by a direct-limit comparison. -/
noncomputable def commonStage (f : ∀ i j : ι, i ≤ j → F i ↪o F j)
    [DirectedSystem F (fun i j h => f i j h)]
    {x y : DirectLimit F (fun i j h => f i j h)}
    (h : Nonempty (CommonStage f x y)) : CommonStage f x y :=
  Classical.choice h

/-- A concrete common-stage witness identifying a quotient representative with a named stage
element.  It is the generic quotient bridge used by canonical direct-limit inclusions. -/
structure RepresentativeStage (f : ∀ i j : ι, i ≤ j → F i ↪o F j)
    [DirectedSystem F (fun i j h => f i j h)]
    (x : DirectLimit F (fun i j h => f i j h)) (i : ι) (y : F i) where
  /-- A stage at which the two representatives agree. -/
  stage : ι
  /-- The selected quotient representative maps to `stage`. -/
  out_le : x.out.1 ≤ stage
  /-- The named stage maps to `stage`. -/
  source_le : i ≤ stage
  /-- The images of the two representatives agree at `stage`. -/
  image_eq : f _ _ out_le x.out.2 = f _ _ source_le y

/-- Choose the setoid witness relating a quotient point to one specified direct-limit
representative.  This construction uses Mathlib's quotient relation directly, so its data does
not depend on a deferred equality theorem. -/
noncomputable def representativeStage (f : ∀ i j : ι, i ≤ j → F i ↪o F j)
    [DirectedSystem F (fun i j h => f i j h)]
    (x : DirectLimit F (fun i j h => f i j h)) (i : ι) (y : F i)
    (h : x = (⟦⟨i, y⟩⟧ : DirectLimit F (fun i j h => f i j h))) :
    RepresentativeStage f x i y :=
  let hrel : (setoid (fun i j h => f i j h)).r x.out ⟨i, y⟩ :=
    Quotient.exact ((Quotient.out_eq x).trans h)
  { stage := hrel.choose
    out_le := hrel.choose_spec.choose
    source_le := hrel.choose_spec.choose_spec.choose
    image_eq := hrel.choose_spec.choose_spec.choose_spec }

/-- The relation on a Mathlib direct-limit carrier induced by the stage preorders.

It records the nonemptiness of a semantic common-stage witness.  The quotient carrier remains
Mathlib's `DirectLimit`, while data-consuming constructions can recover a witness through
`commonStage` without selecting from a theorem with deferred proof debt. -/
def leRel (f : ∀ i j : ι, i ≤ j → F i ↪o F j)
    [DirectedSystem F (fun i j h => f i j h)] :
    DirectLimit F (fun i j h => f i j h) →
      DirectLimit F (fun i j h => f i j h) → Prop :=
  fun x y => Nonempty (CommonStage f x y)

end DirectLimit
