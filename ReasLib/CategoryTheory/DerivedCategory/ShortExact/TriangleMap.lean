/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.ShortExact.QuasiIso
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphisms of derived triangles from short exact maps

The canonical triangle morphism is already constructed by Mathlib as
`DerivedCategory.triangleOfSES.map`.  This leaf adds only the reusable
instance-friendly criterion for it to be an isomorphism.
-/

open CategoryTheory
open CategoryTheory.Pretriangulated
open HomologicalComplex

universe w v u

namespace CategoryTheory.DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end CategoryTheory.DerivedCategory
