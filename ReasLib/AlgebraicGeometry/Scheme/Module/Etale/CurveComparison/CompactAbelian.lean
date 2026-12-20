/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactModules
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Preadditivity of compact representations

For a finite commutative coefficient ring `Λ` and a topological group `G`,
the category `CompactRepresentation.Cat Λ G` inherits its preadditive
structure from the full subcategory of continuous actions. In particular,
equivariant morphisms form additive groups and composition is additive in
both variables.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat

noncomputable section

universe u

namespace CompactModule

variable (Λ : Type u) [CommRing Λ] [Finite Λ]

end CompactModule

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance : Preadditive (Cat Λ G) := inferInstanceAs
  (Preadditive ((continuousAction Λ G).FullSubcategory))

end CompactRepresentation
