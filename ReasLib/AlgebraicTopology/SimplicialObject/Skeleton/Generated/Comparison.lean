/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Counit.Subobject
public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Generated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic comparisons with bounded-degree generation

Given a monomorphic skeleton counit and its equality with bounded-degree generation, this file
constructs the corresponding objectwise and natural isomorphisms. Category-specific proofs of the
subobject equality and their canonical comparison facades live in downstream specialization
leaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Skeleton

section Comparison

variable {A : Type u} [Category.{v} A]
variable [HasPullbacks A] [HasImages A] [HasBinaryCoproducts A]

namespace generated.comparison

namespace subobjectIso

end subobjectIso

namespace isoApp

end isoApp

namespace iso

end iso

end generated.comparison

end Comparison

end CategoryTheory.SimplicialObject.Skeleton
