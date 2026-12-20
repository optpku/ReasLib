/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

/-!
# Induced maps of generic and special fibres

Morphisms of schemes over a domain or a local ring induce morphisms of their
generic or special fibres, respectively. Properness is preserved on these fibres.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The morphism of generic fibres induced by a morphism of schemes over a domain. -/
noncomputable def genericFiberMap {R : Type u} [CommRing R] [IsDomain R]
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y) :
    X.hom.genericFiber ⟶ Y.hom.genericFiber :=
  fiberMap X.hom f.left (𝟙 (Spec (CommRingCat.of R))) Y.hom
    ⟨(Over.w f).trans (Category.comp_id X.hom).symm⟩
    (genericPoint (Spec (CommRingCat.of R)))

/-- The morphism of special fibres induced by a morphism of schemes over a local
ring. -/
noncomputable def specialFiberMap {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y) :
    X.hom.specialFiber ⟶ Y.hom.specialFiber :=
  fiberMap X.hom f.left (𝟙 (Spec (CommRingCat.of R))) Y.hom
    ⟨(Over.w f).trans (Category.comp_id X.hom).symm⟩
    (IsLocalRing.closedPoint R)

end AlgebraicGeometry.Scheme.Hom
