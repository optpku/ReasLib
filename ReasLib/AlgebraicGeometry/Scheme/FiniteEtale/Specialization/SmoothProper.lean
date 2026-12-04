/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Specialization.Surjective
public import ReasLib.Topology.Category.ProfiniteGrp.PrimeToP
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Imports for smooth proper specialization

This module brings together étale fundamental group specialization, geometric
reducedness, and smooth morphisms. It also re-exports the maximal prime-to-`p`
quotient of a profinite group, constructed as the inverse limit of its finite
quotients of order coprime to `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

universe u w

namespace EtaleFundamentalGroup.IsSpecializationMap

end EtaleFundamentalGroup.IsSpecializationMap
