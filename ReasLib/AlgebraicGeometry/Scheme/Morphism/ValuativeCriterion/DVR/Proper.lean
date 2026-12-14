/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.DVR
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyClosed.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.DVR.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ValuativeCriterion.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated.LocallyOfFiniteType

/-!
# Properness from DVR-valuative criteria over locally Noetherian schemes

For finite-type morphisms to locally Noetherian schemes, properness can be tested using the
valuative criterion, the DVR-valuative criterion, or its restriction to canonical residue-field
maps at generic points of irreducible components.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ValuativeCriterion.DVR

end AlgebraicGeometry.ValuativeCriterion.DVR
