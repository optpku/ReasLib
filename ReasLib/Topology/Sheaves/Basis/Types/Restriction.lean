/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Basis.Comparison
public import Mathlib.CategoryTheory.Whiskering

/-!
# Restriction of set-valued sheaves to a topological basis

The explicit restriction functor is sectionwise precomposition with `basisOpenInclusion B`; it is
kept alongside the dense-subsite comparison equivalence because this definitional presentation is
useful for section-level arguments.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

variable {X : TopCat.{u}} {B : Set (Opens X)}

namespace BasisSheaf

end BasisSheaf
