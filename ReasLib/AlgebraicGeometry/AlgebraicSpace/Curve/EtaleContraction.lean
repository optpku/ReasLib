/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Family
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.OverMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

/-!
# Étale-local contraction of a fibre morphism of a family of curves

Given a family of curves over a scheme and a contraction of one fibre onto a
proper scheme over the residue field, with structure-sheaf unit an isomorphism
and vanishing `R¹`, the contraction spreads out after an elementary étale
base change of the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/-- The morphism of algebraic spaces over `S` induced by `S.fromSpecResidueField s`. -/
abbrev residueHom {S : Scheme.{u}} (s : S) :
    ofOver (Over.mk (S.fromSpecResidueField s)) ⟶ ofOver (Over.mk (𝟙 S)) :=
  ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _)

/-- `residueHom s` is `ofOverHomMk` of `S.fromSpecResidueField s`. -/
theorem residueHom_eq {S : Scheme.{u}} (s : S) :
    residueHom s = ofOverHomMk (S.fromSpecResidueField s) (Category.comp_id _) :=
  rfl

/-- The morphism of algebraic spaces over `S` induced by an étale neighbourhood. -/
abbrev etaleHom {S : Scheme.{u}} {s : S} (U : Scheme.EtaleNeighborhood S s) :
    ofOver (Over.mk U.toEtale.hom) ⟶ ofOver (Over.mk (𝟙 S)) :=
  ofOverHomMk U.toEtale.hom (Category.comp_id _)

/-- `etaleHom U` is `ofOverHomMk` of the structure morphism of `U`. -/
theorem etaleHom_eq {S : Scheme.{u}} {s : S} (U : Scheme.EtaleNeighborhood S s) :
    etaleHom U = ofOverHomMk U.toEtale.hom (Category.comp_id _) :=
  rfl

/-- The residue-point map of an étale neighbourhood, viewed as a morphism of
algebraic spaces over `S`. -/
abbrev pointHom {S : Scheme.{u}} {s : S} (U : Scheme.EtaleNeighborhood S s) :
    ofOver (Over.mk (U.toEtale.left.fromSpecResidueField U.point ≫ U.toEtale.hom)) ⟶
      ofOver (Over.mk U.toEtale.hom) :=
  ofOverHomMk (U.toEtale.left.fromSpecResidueField U.point) rfl

/-- `pointHom U` is `ofOverHomMk` of `fromSpecResidueField` at the selected point. -/
theorem pointHom_eq {S : Scheme.{u}} {s : S} (U : Scheme.EtaleNeighborhood S s) :
    pointHom U =
      ofOverHomMk (U.toEtale.left.fromSpecResidueField U.point) rfl :=
  rfl

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
