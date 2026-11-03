/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.CategoryTheory.MorphismProperty.Hypercovering
public import ReasLib.CategoryTheory.Sites.Presheaf.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local hypercovers of presheaves

This leaf owns the topology-relative local-hypercover predicate for an arbitrary augmented
simplicial presheaf. It is independent of any representability condition and is therefore the
common input to both generic homology results and concrete hypercovering constructions.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

open Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C]

namespace IsLocalHypercover

end IsLocalHypercover

end CategoryTheory.SimplicialObject.Augmented
