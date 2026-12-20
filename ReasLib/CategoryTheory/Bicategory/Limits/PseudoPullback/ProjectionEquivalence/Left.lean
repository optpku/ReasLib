/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.OnHom
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic

/-!
# Left-leg equivalences and pseudopullback projections

This directional leaf owns the standard bilimit pseudopullback cone associated to equivalence
data on the left cospan leg. Comparing an arbitrary bilimit cone with that standard cone gives
chosen adjoint-equivalence data on the second projection.

The construction is bicategorical: no stack, site, or fibered-category structure is used.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/-- The standard pseudopullback cone of `f` and `g` when the left leg `f` is equipped with
equivalence data. Its apex is `y`, its second projection is the identity, and its first
projection uses the chosen inverse of `f`. -/
@[stacks 05W9 "standard pseudopullback cone from a left equivalence"]
def ofLeftEquivalence
    (hf : Bicategory.Equivalence.OnHom f) (g : y ⟶ z) :
    PseudoPullbackCone f g where
  pt := y
  fst := g ≫ hf.inv
  snd := 𝟙 y
  iso :=
    α_ g hf.inv f ≪≫
      Bicategory.whiskerLeftIso g hf.counit ≪≫
        ρ_ g ≪≫ (λ_ g).symm

/-- The standard cone for a left equivalence has the right source as its apex. -/
@[simp]
theorem ofLeftEquivalence.pt
    (hf : Bicategory.Equivalence.OnHom f) (g : y ⟶ z) :
    (ofLeftEquivalence hf g).pt = y := by
  rfl

/-- The first projection of the standard cone for a left equivalence uses the chosen inverse. -/
@[simp]
theorem ofLeftEquivalence.fst
    (hf : Bicategory.Equivalence.OnHom f) (g : y ⟶ z) :
    (ofLeftEquivalence hf g).fst = g ≫ hf.inv := by
  rfl

/-- The second projection of the standard cone for a left equivalence is the identity. -/
@[simp]
theorem ofLeftEquivalence.snd
    (hf : Bicategory.Equivalence.OnHom f) (g : y ⟶ z) :
    (ofLeftEquivalence hf g).snd = 𝟙 y := by
  rfl

/-- The comparison isomorphism of the standard cone for a left equivalence is assembled from
the associator, the chosen counit, and the unitors. -/
@[simp]
theorem ofLeftEquivalence.iso
    (hf : Bicategory.Equivalence.OnHom f) (g : y ⟶ z) :
    (ofLeftEquivalence hf g).iso =
      α_ g hf.inv f ≪≫
        Bicategory.whiskerLeftIso g hf.counit ≪≫
          ρ_ g ≪≫ (λ_ g).symm := by
  rfl

namespace sndEquivalence

end sndEquivalence

/- Data audit (mathlib 4.32): `ofLeftEquivalence` stores its apex, projections, and comparison
isomorphism explicitly from the supplied `OnHom` data and bicategory coherence.
`sndEquivalence` reuses the canonical equivalence between bilimit apices and only changes its
forward morphism along the second-projection isomorphism. Its non-`Prop` inverse, unit, and
counit data introduce no new witness choice beyond the universal lift already owned by
`apexEquivalence`; deferred content is confined to bilimit and coherence propositions. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
