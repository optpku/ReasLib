/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.Intersection

/-!
# Weights of special-fibre components

For a scheme over a discrete valuation ring, `componentWeight` assigns a
natural number to each reduced irreducible component of the closed fibre.
It is the finrank of the component's algebra of global sections over the
residue field, using the algebra structure induced by the component's map
to the residue field spectrum.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.SpecialFiber

/-- The residue-field degree of the global-sections algebra of a special-fibre component. -/
noncomputable def componentWeight
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) : ℕ :=
  @Module.finrank
    ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
    (Scheme.Hom.globalSectionsAlg (componentToResidueField f i))
    inferInstance inferInstance
    (@Algebra.toModule
      ((Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R))
      (Scheme.Hom.globalSectionsAlg (componentToResidueField f i))
      inferInstance inferInstance
      (Scheme.Hom.globalSectionsAlgebra (componentToResidueField f i)))

end AlgebraicGeometry.Scheme.Hom.SpecialFiber
