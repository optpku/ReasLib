/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.CommSq

/-!
# Objectwise adjunction base-change maps

Mathlib owns the general mates equivalence for a square of left adjoints.
This leaf gives its right mate at a single object together with the
adjunction-transpose predicate used by applications that construct or compare
one component at a time.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uDX uDX' uDY uDY' vDX vDX' vDY vDY'

namespace CategoryTheory

section

variable {DX : Type uDX} {DX' : Type uDX'} {DY : Type uDY} {DY' : Type uDY'}
variable [Category.{vDX} DX] [Category.{vDX'} DX'] [Category.{vDY} DY] [Category.{vDY'} DY']

variable
  (Lf : DY ⥤ DX)
  (Lf' : DY' ⥤ DX')
  (Lg : DY ⥤ DY')
  (Lg' : DX ⥤ DX')
  (Rf : DX ⥤ DY)
  (Rf' : DX' ⥤ DY')
  (adj_f : Lf ⊣ Rf)
  (adj_f' : Lf' ⊣ Rf')
  (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg')

/-- A morphism is the objectwise right mate of a square of left adjoints exactly when its
transpose is the square comparison followed by the first adjunction counit. -/
def IsDerivedBaseChangeMap
    (K : DX)
    (η : Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K)) : Prop :=
  ((adj_f'.homEquiv (Lg.obj (Rf.obj K)) (Lg'.obj K)).symm η) =
    (squareIso.hom.app (Rf.obj K) ≫ Lg'.map (adj_f.counit.app K))

/-- The objectwise right mate of `squareIso`, expressed using Mathlib's `mateEquiv`.

The historical name is retained because derived-category applications conventionally call this
component their derived base-change map. -/
noncomputable def derivedBaseChangeMap
    (K : DX) :
    Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K) :=
  (mateEquiv adj_f adj_f' squareIso.hom).app K

namespace DerivedBaseChange

/- The right-square form is the interface needed by lower-shriek/forgetful comparisons.  It keeps
the square itself explicit, so a caller can choose the canonical derived model appropriate to its
site or geometric presentation. -/

/-- The mate of an explicit square of right adjoints.

Given `Lf ⊣ Rf` and `Lf' ⊣ Rf'`, a square
`Rf ⋙ G ⟶ H ⋙ Rf'` determines a natural transformation
`G ⋙ Lf' ⟶ Lf ⋙ H`.  The square is deliberately an argument rather than an ambient instance:
in derived applications it records the chosen comparison between forgetful functors. -/
@[stacks 02N8 "right-adjoint square mate"]
noncomputable def mapOfRight
    {Lf : DY ⥤ DX} {Lf' : DY' ⥤ DX'}
    {Rf : DX ⥤ DY} {Rf' : DX' ⥤ DY'}
    {G : DY ⥤ DY'} {H : DX ⥤ DX'}
    (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
    (square : TwoSquare Rf H G Rf') :
    G ⋙ Lf' ⟶ Lf ⋙ H :=
  ((mateEquiv adj_f adj_f').symm square)

/-- The fully explicit implementation of the natural transformation obtained by taking the right
mate of a square of left adjoints. -/
@[stacks 02N8 "unbounded derived base-change mate"]
noncomputable def mapExplicit :
    Rf ⋙ Lg ⟶ Lg' ⋙ Rf' :=
  (mateEquiv adj_f adj_f' squareIso.hom)

/-- The natural transformation obtained by taking the right mate of a square of left adjoints.
The adjunctions and the square determine all six functors, so they remain implicit here. -/
@[stacks 02N8 "unbounded derived base-change mate"]
noncomputable def map
    {Lf : DY ⥤ DX} {Lf' : DY' ⥤ DX'}
    {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'}
    {Rf : DX ⥤ DY} {Rf' : DX' ⥤ DY'}
    (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
    (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg') :
    Rf ⋙ Lg ⟶ Lg' ⋙ Rf' :=
  mapExplicit Lf Lf' Lg Lg' Rf Rf' adj_f adj_f' squareIso

/-- The component of the canonical derived base-change transformation at `K`. -/
@[stacks 02N8 "unbounded derived base-change component"]
noncomputable abbrev app
    {Lf : DY ⥤ DX} {Lf' : DY' ⥤ DX'}
    {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'}
    {Rf : DX ⥤ DY} {Rf' : DX' ⥤ DY'}
    (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
    (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg') (K : DX) :
    Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K) :=
  (map adj_f adj_f' squareIso).app K

/-- The objectwise predicate for a component of the canonical derived base-change map. -/
@[stacks 02N8 "unbounded derived base-change component specification"]
abbrev IsMapAt
    {Lf : DY ⥤ DX} {Lf' : DY' ⥤ DX'}
    {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'}
    {Rf : DX ⥤ DY} {Rf' : DX' ⥤ DY'}
    (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
    (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg') (K : DX)
    (η : Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K)) : Prop :=
  IsDerivedBaseChangeMap Lf Lf' Lg Lg' Rf Rf' adj_f adj_f' squareIso K η

/-- The natural-transformation form of the derived base-change specification. -/
@[stacks 02N8 "unbounded derived base-change specification"]
def IsMap
    {Lf : DY ⥤ DX} {Lf' : DY' ⥤ DX'}
    {Lg : DY ⥤ DY'} {Lg' : DX ⥤ DX'}
    {Rf : DX ⥤ DY} {Rf' : DX' ⥤ DY'}
    (adj_f : Lf ⊣ Rf) (adj_f' : Lf' ⊣ Rf')
    (squareIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg')
    (η : Rf ⋙ Lg ⟶ Lg' ⋙ Rf') : Prop :=
  ∀ K, IsMapAt adj_f adj_f' squareIso K (η.app K)

end DerivedBaseChange

end

end CategoryTheory
