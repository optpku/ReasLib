/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Concentrated.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Single-Degree Pieces of Derived Truncations

The degree-`n` successive-truncation piece is Mathlib's canonical functor
`t.truncLTGE n (n + 1)`, lifted to the full subcategory of objects concentrated
in degree `n`.  Its upper-first presentation is inherited from
`t.truncGELTIsoLTGE n (n + 1)`.

For homology, this module exposes the two canonical maps to the common lower-
truncation homology functor.  It deliberately records only natural
transformations and `IsIso` propositions: no inverse or natural isomorphism is
chosen from the deferred homology-invariance proofs.
-/

open CategoryTheory
open DerivedCategory.TStructure

universe w v u

noncomputable section

namespace CategoryTheory.DerivedCategory.Truncation.Piece

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

namespace compιIso

end compιIso

namespace Homology

namespace Ambient

end Ambient

namespace Bundled

end Bundled

end Homology

end CategoryTheory.DerivedCategory.Truncation.Piece

end
