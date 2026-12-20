/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation

/-!
# Étale scheme charts of a cartesian square of algebraic spaces

A chart of a morphism square of algebraic spaces over `S` consists of étale scheme
objects `U → X`, `V → Y`, and `V' → Y'` together with morphisms of schemes over `S`
making the two squares commute. The remaining vertex is the chosen scheme fibre
product `U' = V' ×_V U`, and cartesianness of the ambient square induces `U' → X'`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

variable {S : Scheme.{u}} {X' X Y' Y : AlgebraicSpace S}

/-- An étale scheme chart of a square of algebraic spaces over `S`, with vertices
`U` étale over `X`, `V` étale over `Y`, and `V'` étale over `Y'`. -/
structure EtaleBaseChangeChart (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) where
  /-- The étale scheme object `U` of the small étale site of `X`. -/
  U : smallEtaleSite X
  /-- The étale scheme object `V` of the small étale site of `Y`. -/
  V : smallEtaleSite Y
  /-- The étale scheme object `V'` of the small étale site of `Y'`. -/
  V' : smallEtaleSite Y'
  /-- The morphism of schemes over `S` from `U` to `V`. -/
  mapU : U.left ⟶ V.left
  /-- The morphism of schemes over `S` from `V'` to `V`. -/
  mapV' : V'.left ⟶ V.left
  /-- The square `U → X`, `V → Y`, `U → V` commutes with `f`. -/
  wU : U.hom ≫ f = ofOverMap mapU ≫ V.hom
  /-- The square `V' → Y'`, `V → Y`, `V' → V` commutes with `g`. -/
  wV' : V'.hom ≫ g = ofOverMap mapV' ≫ V.hom

namespace EtaleBaseChangeChart

variable {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- Reconstruct an étale base-change chart from its three étale scheme objects, the two
morphisms of schemes over `S`, and the two commuting squares. -/
def of (U : smallEtaleSite X) (V : smallEtaleSite Y) (V' : smallEtaleSite Y')
    (mapU : U.left ⟶ V.left) (mapV' : V'.left ⟶ V.left)
    (wU : U.hom ≫ f = ofOverMap mapU ≫ V.hom)
    (wV' : V'.hom ≫ g = ofOverMap mapV' ≫ V.hom) :
    EtaleBaseChangeChart g' f' f g where
  U := U
  V := V
  V' := V'
  mapU := mapU
  mapV' := mapV'
  wU := wU
  wV' := wV'

/-- The chosen scheme fibre product `U' = V' ×_V U` of a chart. -/
def schemeU' (c : EtaleBaseChangeChart g' f' f g) : Scheme.{u} :=
  pullback c.mapU.left c.mapV'.left

/-- The projection `U' ⟶ U` of the chosen scheme fibre product. -/
def fst (c : EtaleBaseChangeChart g' f' f g) : c.schemeU' ⟶ c.U.left.left :=
  pullback.fst c.mapU.left c.mapV'.left

/-- The projection `U' ⟶ V'` of the chosen scheme fibre product. -/
def snd (c : EtaleBaseChangeChart g' f' f g) : c.schemeU' ⟶ c.V'.left.left :=
  pullback.snd c.mapU.left c.mapV'.left

/-- The object of `Sch/S` with underlying scheme `U'` and structure morphism through `U`. -/
def overObj (c : EtaleBaseChangeChart g' f' f g) : Over S :=
  Over.mk (c.fst ≫ c.U.left.hom)

end EtaleBaseChangeChart

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
