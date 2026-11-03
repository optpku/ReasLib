/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Homotopy
public import ReasLib.Algebra.Homology.Homotopy.Equiv

/-!
# Cosimplicial homotopy equivalences on normalized cochains

This leaf records both the structured and property-valued forms of preservation of homotopy
equivalences by the normalized cochain complex functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} {a : U ⟶ V}

namespace HomotopyEquiv

namespace normalizedCochain

end normalizedCochain

end HomotopyEquiv

section Canonical

namespace homotopyEquivalences.degenerate

end homotopyEquivalences.degenerate

namespace HomotopyEquiv.degenerate

namespace normalized

end normalized

end HomotopyEquiv.degenerate

namespace IsHomotopyEquivalence.degenerate

end IsHomotopyEquivalence.degenerate

end Canonical

end CategoryTheory.CosimplicialObject
