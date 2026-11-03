/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Pointwise.Product.AddCommGrp
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat

noncomputable section

universe u

section

/- Exercise 111.32.9 (1): the rule U ↦ ∏_{x ∈ U} A x, with the product-reindexing restriction
maps, defines a sheaf of abelian groups. -/

/- Exercise 111.32.9 (2): on the indiscrete two-point space with constant integer fibres, the
stalk of the pointwise product sheaf at a point is not isomorphic to the fibre at that point. -/

end

end
