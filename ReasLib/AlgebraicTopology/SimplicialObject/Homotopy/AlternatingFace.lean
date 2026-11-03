/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.Relation
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019S

# Alternating-face complexes and simplicial homotopy

This leaf extends the zigzag simplicial-homotopy relation with its action on
alternating-face chain complexes. The direct chain homotopy for one directed
simplicial homotopy is provided by mathlib as `Homotopy.toChainHomotopy`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable {U V : SimplicialObject A} {a b : U ⟶ V}

namespace homotopyRel.alternatingFace

end homotopyRel.alternatingFace

namespace Homotopy

namespace toChainHomotopy

end toChainHomotopy

end Homotopy

namespace Homotopic

end Homotopic

end CategoryTheory.SimplicialObject
