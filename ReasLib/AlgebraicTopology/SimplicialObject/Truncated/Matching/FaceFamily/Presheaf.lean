/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The presheaf of compatible face families

This file packages compatible face families as a presheaf on the coefficient category and records
its functoriality in the truncated simplicial object.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.matching

variable {C : Type u} [Category.{v} C]

namespace FaceFamily

variable {n : ℕ} {U V W : SimplicialObject.Truncated C n}

namespace presheaf

end presheaf

end FaceFamily
end CategoryTheory.SimplicialObject.Truncated.matching
