/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension

/-!
# Associated cycles of closed subschemes

This file defines the multiplicities of the irreducible components of a closed subscheme and
the cycle obtained by summing the components of a fixed dimension with those multiplicities.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The multiplicity of a component of a closed subscheme is the length of its stalk as a
module over the ambient stalk. -/
noncomputable def componentMultiplicity [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) : ℕ :=
  (Module.length (X.presheaf.stalk (Z.subschemeι ξ.1))
    ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap ξ.1).hom).obj
      (ModuleCat.of (Z.subscheme.presheaf.stalk ξ.1)
        (Z.subscheme.presheaf.stalk ξ.1)))).toNat

/-- The singleton algebraic cycle of a component, weighted by its multiplicity in the closed
subscheme. -/
noncomputable def componentCycle [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) : AlgebraicCycle X ℤ :=
  @Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
    (Z.subschemeι ξ.1) (componentMultiplicity Z ξ : ℤ)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
