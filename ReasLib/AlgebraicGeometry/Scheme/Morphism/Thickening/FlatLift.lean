/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic

/-!
# Flat first-order lifts of scheme morphisms

A flat lift of a flat morphism `f : X ⟶ S` across a first-order thickening
`t : S ⟶ S'` is a pair `(f' : X' ⟶ S', a : X ≅ X' ×_{S'} S)` with `f'` flat
and `a` over `S`. The cartesian packaging is an `IsPullback` square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Thickening

open AlgebraicGeometry.RingedSpace.Thickening (kernelMapOf Solution)
open AlgebraicGeometry.RingedSpace.Hom (idealModule 
  pullbackPushforwardAdjunction)

variable {S S' X : Scheme.{u}}

/-- A flat first-order lift of `f : X ⟶ S` across a first-order thickening
`t : S ⟶ S'`: a flat ambient morphism `f' : X' ⟶ S'` whose closed fibre is
`S`-isomorphic to `X`. -/
structure FlatLift (t : S ⟶ S') [IsFirstOrderThickening t] (f : X ⟶ S) [Flat f] where
  /-- The ambient scheme `X'` of the lift. -/
  space : Scheme.{u}
  /-- The ambient morphism `f' : X' ⟶ S'`. -/
  f' : space ⟶ S'
  /-- The ambient morphism is flat. -/
  flat : Flat f'
  /-- The closed-fibre morphism `i : X ⟶ X'`. -/
  i : X ⟶ space
  /-- The square with `f`, `i`, `t`, and `f'` is cartesian. -/
  isPullback : IsPullback f i t f'

namespace FlatLift

variable {t : S ⟶ S'} [IsFirstOrderThickening t] {f : X ⟶ S} [Flat f]

/-- Assemble a flat lift from an ambient morphism, a closed-fibre morphism, and a
cartesian square. -/
def of {X' : Scheme.{u}} (f' : X' ⟶ S') [Flat f'] (i : X ⟶ X')
    (isPullback : IsPullback f i t f') : FlatLift t f where
  space := X'
  f' := f'
  flat := inferInstance
  i := i
  isPullback := isPullback

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

/-- The commutative square of a flat lift. -/
theorem sq (L : FlatLift t f) : CommSq f L.i t L.f' :=
  L.isPullback.toCommSq

/-- The specified isomorphism `a : X ≅ X' ×_{S'} S` with the closed fibre of a flat lift. -/
def iso (L : FlatLift t f) : X ≅ pullback L.f' t :=
  L.isPullback.flip.isoPullback

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): export this private dependency
-- so the dependent public constructions can use it without publishing its name.

-- Local declaration justification (module visibility): this dependent public construction
-- needs its private implementation certificates available during elaboration.

/-- Morphisms of flat lifts: an isomorphism of ambient schemes over `S'` reducing to
the identity on the closed fibre `X`. -/
structure Hom (L₁ L₂ : FlatLift t f) where
  /-- The underlying morphism of ambient schemes. -/
  hom : L₁.space ⟶ L₂.space
  /-- The morphism is over `S'`. -/
  over : hom ≫ L₂.f' = L₁.f'
  /-- The morphism reduces to the identity on `X`. -/
  restrict : L₁.i ≫ hom = L₂.i
  /-- The underlying morphism is an isomorphism. -/
  isIso : IsIso hom

namespace Hom

/-- Assemble a morphism of flat lifts from an isomorphism of ambient schemes compatible
with `f'` and `i`. -/
def of {L₁ L₂ : FlatLift t f} (hom : L₁.space ⟶ L₂.space)
    (over : hom ≫ L₂.f' = L₁.f') (restrict : L₁.i ≫ hom = L₂.i)
    [IsIso hom] : Hom L₁ L₂ where
  hom := hom
  over := over
  restrict := restrict
  isIso := inferInstance

/-- A morphism of flat lifts is over `S'`, reduces to `id` on `X`, and is an
isomorphism. -/
theorem spec {L₁ L₂ : FlatLift t f} (φ : Hom L₁ L₂) :
    φ.hom ≫ L₂.f' = L₁.f' ∧ L₁.i ≫ φ.hom = L₂.i ∧ IsIso φ.hom := ⟨φ.over, φ.restrict, φ.isIso⟩

/-- The identity isomorphism of a flat lift. -/
def id (L : FlatLift t f) : Hom L L where
  hom := 𝟙 L.space
  over := Category.id_comp L.f'
  restrict := Category.comp_id L.i
  isIso := inferInstance

/-- Composition of compatible ambient isomorphisms of flat lifts. -/
def comp {L₁ L₂ L₃ : FlatLift t f} (φ : Hom L₁ L₂) (ψ : Hom L₂ L₃) :
    Hom L₁ L₃ where
  hom := φ.hom ≫ ψ.hom
  over := by rw [Category.assoc, ψ.over, φ.over]
  restrict := by rw [← Category.assoc, φ.restrict, ψ.restrict]
  isIso := IsIso.comp_isIso' φ.isIso ψ.isIso

end Hom

/-- Automorphisms of a given flat lift over `S'` which reduce to the identity on the
closed fibre `X ≅ X' ×_{S'} S`. -/
structure ReduceIdAuto (L : FlatLift t f) where
  /-- The underlying automorphism of the ambient scheme. -/
  hom : L.space ⟶ L.space
  /-- The automorphism is over `S'`. -/
  over : hom ≫ L.f' = L.f'
  /-- The automorphism reduces to the identity on `X`. -/
  restrict : L.i ≫ hom = L.i
  /-- The underlying morphism is an isomorphism. -/
  isIso : IsIso hom

namespace ReduceIdAuto

/-- Assemble a reducing-to-identity automorphism from an ambient automorphism over
`S'` fixing `X`. -/
def of {L : FlatLift t f} (hom : L.space ⟶ L.space)
    (over : hom ≫ L.f' = L.f') (restrict : L.i ≫ hom = L.i)
    [IsIso hom] : ReduceIdAuto L where
  hom := hom
  over := over
  restrict := restrict
  isIso := inferInstance

/-- The identity automorphism of a flat lift. -/
def id (L : FlatLift t f) : ReduceIdAuto L where
  hom := 𝟙 L.space
  over := Category.id_comp L.f'
  restrict := Category.comp_id L.i
  isIso := inferInstance

/-- A reducing-to-identity automorphism is over `S'`, fixes `X`, and is an
isomorphism. -/
theorem spec {L : FlatLift t f} (φ : ReduceIdAuto L) :
    φ.hom ≫ L.f' = L.f' ∧ L.i ≫ φ.hom = L.i ∧ IsIso φ.hom := ⟨φ.over, φ.restrict, φ.isIso⟩

/-- The underlying morphism of flat lifts associated to a reducing-to-identity automorphism. -/
def toHom {L : FlatLift t f} (φ : ReduceIdAuto L) : Hom L L where
  hom := φ.hom
  over := φ.over
  restrict := φ.restrict
  isIso := φ.isIso

end ReduceIdAuto

end FlatLift

end AlgebraicGeometry.Scheme.Thickening
