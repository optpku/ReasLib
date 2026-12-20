/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Field
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.Sober

/-!
# The geometric generic point and its fundamental-group map

For an irreducible scheme `X`, the separable closure of the residue field at
the generic point gives a geometric point above it and hence a point of the
small étale site. The canonical morphism from the spectrum of the generic
residue field to `X` induces a continuous homomorphism on the étale fundamental
groups based at these points.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme
variable (X : Scheme.{u}) [IrreducibleSpace X]

/-- The separably closed geometric generic point is the separable-closure
point of the actual generic residue field followed by its canonical map to X. -/
def geometricGenericPoint :
    Spec (.of (SeparableClosure (X.residueField (genericPoint X)))) ⟶ X :=
  separableClosurePoint (X.residueField (genericPoint X)) ≫ X.fromSpecResidueField (genericPoint X)

/-- The corresponding actual point of the small étale site of X. -/
def genericEtalePoint : (smallEtaleTopology X).Point :=
  pointSmallEtale (geometricGenericPoint X)

/-- The geometric generic point has the actual generic point as its image. -/
theorem geometricGenericPoint_image : geometricGenericPoint X default = genericPoint X :=
  Scheme.fromSpecResidueField_apply (genericPoint X) _

/-- The canonical map on fundamental groups induced by the residue-field
point morphism Spec kappa(eta) to X, at its specified separable-closure point. -/
def genericPointFundamentalMap :
    ContinuousMonoidHom
      (fundamentalGroup (separableClosurePoint (X.residueField (genericPoint X))))
      (fundamentalGroup (geometricGenericPoint X)) :=
  Hom.fundamentalGroupMap (X.fromSpecResidueField (genericPoint X))
    (separableClosurePoint (X.residueField (genericPoint X)))

end AlgebraicGeometry.Scheme
