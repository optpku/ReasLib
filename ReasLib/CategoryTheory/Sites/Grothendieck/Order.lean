/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# The order on Grothendieck topologies

This module re-exports Mathlib's theory of Grothendieck topologies defined by
covering sieves. The topologies on a fixed category form a complete lattice
ordered by inclusion of the sets of covering sieves at each object.

## References

Mathlib's covering-sieve definition follows Saunders Mac Lane and Ieke Moerdijk,
*Sheaves in Geometry and Logic*, Chapter III, Section 2.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GrothendieckTopology
