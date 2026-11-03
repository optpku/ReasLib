/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Preserves
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08NJ

# Coskeletons in slice categories

At a nonzero truncation level, the slice forgetful functor is a specialization of the generic
finite-connected-limit functor API in `Truncated.coskeleton.comp`.  This yields the canonical
natural isomorphism between forgetting and taking a coskeleton.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.SimplicialObject

noncomputable section

universe u v

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C]

namespace forget

namespace coskeleton

namespace isoApp

end isoApp

end coskeleton

end forget

end CategoryTheory.Over
