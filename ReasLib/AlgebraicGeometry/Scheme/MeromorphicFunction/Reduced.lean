/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization

/-!
# Meromorphic functions on reduced schemes

On a reduced scheme with finitely many irreducible components on quasi-compact opens, the
meromorphic-function sheaf is controlled by the residue fields at the generic points. Its stalks
and its sections on affine opens are total quotient rings.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The direct image on `X` of the structure sheaf of the spectrum of the residue field at a
generic point. -/
abbrev genericPointResidueFieldPushforwardSheaf
    (X : Scheme.{u}) (η : genericPoints X) : TopCat.Sheaf CommRingCat X.toTopCat :=
  (TopCat.Sheaf.pushforward CommRingCat (X.fromSpecResidueField η.1).base).obj
    (Spec (X.residueField η.1)).sheaf

/-- The product of the direct images of the residue-field structure sheaves at the generic
points of `X`. -/
abbrev genericPointResidueFieldPushforwardProductSheaf
    (X : Scheme.{u}) : TopCat.Sheaf CommRingCat X.toTopCat :=
  ∏ᶜ fun η : genericPoints X ↦ genericPointResidueFieldPushforwardSheaf X η

namespace Scheme.MeromorphicFunction.Reduced

end Scheme.MeromorphicFunction.Reduced

end AlgebraicGeometry
