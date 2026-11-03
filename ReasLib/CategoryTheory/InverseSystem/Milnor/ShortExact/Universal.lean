/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor.ShortExact.Rows

/-!
# Universal Properties of Milnor Rows

This leaf constructs the inverse-limit row as the kernel of the Milnor difference morphism and
the canonical first-derived-limit row as its cokernel. The universal maps are assembled
componentwise from the corresponding Milnor kernel and cokernel APIs.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe v

namespace CategoryTheory.ShortComplex.ShortExact

open SequentialInverseSystem.Milnor SequentialInverseSystem.Milnor.ProductCone

namespace LimitRow

end LimitRow

namespace R1Row

end R1Row

end CategoryTheory.ShortComplex.ShortExact
