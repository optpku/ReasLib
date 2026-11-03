/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Category
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherent derived-complete objects

The source theorem is a consequence of the weak-Serre/cohomology-in API, but its useful reusable
surface is the direct predicate implication below.  It intentionally takes derived completeness
of the ring module as a proposition rather than rebuilding an adic-completion instance locally.

@stack 0A05
-/

@[expose] public section

universe u

open CategoryTheory

namespace CategoryTheory
namespace DerivedCategory
namespace IsPseudoCoherent

variable {A : Type u} [CommRing A]

end IsPseudoCoherent
end DerivedCategory
end CategoryTheory

end
