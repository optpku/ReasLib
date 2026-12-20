/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyCategory
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019N

# Homotopy equivalences and the simplicial homotopy category

This file relates structured simplicial homotopy equivalences to isomorphisms in the quotient
by simplicial homotopy.  It is kept separate from both underlying owners so that neither the
relation nor its structured equivalences depend on the specialized quotient category.
-/

@[expose] public section

universe u v

namespace CategoryTheory.SimplicialObject.HomotopyCategory

variable {C : Type u} [Category.{v} C]
variable {U V : SimplicialObject C}

/-- A simplicial homotopy equivalence induces an isomorphism in the simplicial homotopy
category. -/
@[stacks 019N "homotopy equivalence gives an isomorphism in the homotopy category"]
def isoOfEquiv (e : HomotopyEquiv U V) :
    (quotient C).obj U ≅ (quotient C).obj V :=
  e.toIso

namespace isoOfEquiv

end isoOfEquiv

namespace equivOfIso

end equivOfIso

namespace quotient

end quotient

end CategoryTheory.SimplicialObject.HomotopyCategory
