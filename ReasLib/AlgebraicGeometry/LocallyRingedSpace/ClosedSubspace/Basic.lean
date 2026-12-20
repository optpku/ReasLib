/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.LocalGeneration

/-!
# Closed subspaces associated to ideal subobjects

The association predicate uses an explicit ideal input and explicit evidence.
It is deliberately not a typeclass: the chosen representative of an ideal
subobject is mathematical data, not a canonical instance-search output.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

namespace ClosedSubspace

/-- A morphism `i : Z ⟶ X` exhibits `Z` as a closed subspace associated to `I`
when it is a closed immersion with kernel ideal subobject `I`. -/
@[stacks 01HN "associated closed subspace predicate"]
structure IsAssociated
    {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) (I : IdealSubobject X) : Prop
    extends IsClosedImmersion i where
  /-- The kernel ideal of the closed immersion is the specified ideal subobject. -/
  ideal_eq : Hom.kernelIdealSubobject i = I

end ClosedSubspace

namespace ClosedSubspace

/-- Closed-immersion and kernel-identification data construct an associated closed subspace. -/
def IsAssociated.ofConditions
    {X Z : LocallyRingedSpace.{u}} {i : Z ⟶ X} {I : IdealSubobject X}
    (hclosed : IsClosedImmersion i)
    (hideal : Hom.kernelIdealSubobject i = I) :
    IsAssociated i I :=
  ⟨hclosed, hideal⟩

/-- The explicit canonical isomorphism from the kernel ideal sheaf of an associated closed
subspace to the module represented by its specified ideal subobject. -/
@[stacks 01HN "associated ideal sheaf isomorphism"]
noncomputable def IsAssociated.idealSheafIso
    {X Z : LocallyRingedSpace.{u}} {i : Z ⟶ X} {I : IdealSubobject X}
    (hi : IsAssociated i I) :
    Hom.kernelIdealSheaf i ≅ I.toModule :=
  (RingedSpace.Hom.kernelIdealIso i.toShHom).symm ≪≫
    Subobject.underlying.mapIso (eqToIso hi.ideal_eq)

end ClosedSubspace

end AlgebraicGeometry.LocallyRingedSpace
