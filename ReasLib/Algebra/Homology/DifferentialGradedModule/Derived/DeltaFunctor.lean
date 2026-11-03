/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Abelian
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Hom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangle
public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Delta Functor to the Derived Category of a DG Algebra

An arbitrary short exact sequence of right differential graded modules is compared with the
mapping cone of its first map.  The cone-to-quotient comparison is a quasi-isomorphism, so its
inverse after localization gives the canonical connecting morphism.  The resulting construction
packages `DifferentialGradedModule.Derived.fromModules` as a reusable `DeltaFunctor`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Derived.Delta

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.Derived.Delta
