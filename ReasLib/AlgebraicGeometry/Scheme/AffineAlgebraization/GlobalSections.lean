/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
public import ReasLib.CategoryTheory.Functor.SectionsTerminal
public import ReasLib.Topology.Sheaves.Glue
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison

/-!
# Global-section comparison for affine algebraization

This file compares the neighborhood-colimit presentation of ideal-power quotient sections with
their global sections and constructs the resulting map to the infinitesimal inverse limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The two-open cover used to extend a quotient section: its given neighborhood and the
complement of the ideal support. -/
def supportExtensionCover (S : AffineAlgebraizationSetup A) (V : OpenNeighborhoods S) :
    Bool → Opens S.U
  | false => V.1
  | true => (idealOnOpen S).openComplement

end AlgebraicGeometry.AffineAlgebraizationSetup
