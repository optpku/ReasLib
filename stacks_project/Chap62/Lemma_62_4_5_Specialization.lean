/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GenericSpecialMap
public import stacks_project.Chap62.Lemma_62_4_1_Specialization

/-!
# Induced maps of generic and special fibres

The induced generic- and special-fibre morphisms and their properties are
provided by the shared fibre-map API. Complete types are retained below.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

#check (AlgebraicGeometry.Scheme.Hom.genericFiberMap : ∀ {R : Type u} [CommRing R] [IsDomain R]
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y),
    X.hom.genericFiber ⟶ Y.hom.genericFiber)

#check (AlgebraicGeometry.Scheme.Hom.specialFiberMap : ∀ {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y),
    X.hom.specialFiber ⟶ Y.hom.specialFiber)

end AlgebraicGeometry.Scheme.Hom
