/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.FullSubsite
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.StandardTopology

section Nested

variable (τ : StandardTopology) (X : Scheme.{u})
variable (P₁ P₂ : ObjectProperty (Over X))  

/- Lemma 59.49.2 (1): the inclusion of the nested full subcategories is fully faithful. -/

/- Lemma 59.49.2 (2): the inclusion of the nested full subsites is continuous. -/

/- Lemma 59.49.2 (3): the inclusion of the nested full subsites is cocontinuous. -/

/- Lemma 59.49.2 (4): the canonical map from lower shriek of the structure sheaf on the
smaller full subsite to the structure sheaf on the larger full subsite is an isomorphism. -/

end Nested

end AlgebraicGeometry.StandardTopology
