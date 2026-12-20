/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Residue fields of étale neighborhoods

For an étale neighborhood of a point `s` of a scheme `S`, the structural
morphism makes the residue field at the selected point an algebra over
the residue field of `S` at `s`. The instance `residueFieldAlgebra` obtains
this structure by identifying the image of the selected point with `s`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood

/-- The residue field at the selected point of an étale neighbourhood carries
the canonical algebra structure over the residue field at the base point. -/
noncomputable instance residueFieldAlgebra {S : Scheme.{u}} {s : S}
    (U : EtaleNeighborhood S s) :
    Algebra (S.residueField s) (U.toEtale.left.residueField U.point) :=
  Eq.ndrec (motive := fun t : S ↦
      Algebra (S.residueField t) (U.toEtale.left.residueField U.point))
    (Scheme.Hom.residueFieldAlgebra U.toEtale.hom U.point) U.map_point

end AlgebraicGeometry.Scheme.EtaleNeighborhood
