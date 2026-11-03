/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology of Derived Truncations

This leaf gives the degree-range forms of the standard cohomology invariance
of lower and upper truncations. It also packages the canonical homology maps
as natural transformations, without choosing inverses for their components.
-/

open CategoryTheory
open DerivedCategory.TStructure

universe w v u

namespace CategoryTheory

namespace DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

namespace TruncGE

end TruncGE

namespace TruncLT

end TruncLT

section Compatibility

/-! These declarations preserve the pre-neutralization names used by older chapter files.
The names are intentionally kept as bridges only; new code should use the namespaced
`TruncGE.homologyMap_isIso` and `TruncLT.homologyMap_isIso` owners above. -/

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end Compatibility

end DerivedCategory

end CategoryTheory
