/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial
import Mathlib.CategoryTheory.Sites.LeftExact
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

noncomputable section

universe u

section

variable {X U : TopCat.{u}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)

/- Exercise 111.32.5 (1): on sheaves of sets, pullback along an open immersion
has a left adjoint given by extension by the empty set. -/

/- Exercise 111.32.5 (2): the stalk at a point of `U` is canonically isomorphic
to the extended stalk at its image in `X`. -/

/- Exercise 111.32.5 (3): outside the image of `j`, extension by the empty set
has empty stalks. -/

end

section

variable {X U : TopCat.{u}} (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j)

/- Exercise 111.32.5 (4): on sheaves of abelian groups, pullback along the
open immersion has a left adjoint given by extension by zero. -/

/- Exercise 111.32.5 (5): the abelian stalk at a point of `U` is canonically
isomorphic to the extended stalk at its image in `X`. -/

/- Exercise 111.32.5 (6): outside the image of `j`, extension by zero has
zero abelian stalks. -/

end

section

variable {X : TopCat.{u}} (U : Opens X)

/- Exercise 111.32.5 (7): extension by the empty set from a proper open
subset is not left exact, so it differs from extension by zero. -/

/- Exercise 111.32.5 (8): extension by zero on sheaves of abelian groups is
exact. -/

end
