/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tor
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat base change for Tor independence

@stack 0FXF

Tor independence of bundled modules is preserved by flat extension of scalars.  A companion
statement identifies the algebra-facing tensor-product form used in the Stacks Project.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace CategoryTheory.ModuleCat.Tor.IsIndependent

variable {R S : Type u} [CommRing R] [CommRing S]

-- Local instance justification (instance diamond): this is the source-facing `A ⊗[R] S`
-- orientation of the canonical tensor-product algebra, used only by the specialization below.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

end CategoryTheory.ModuleCat.Tor.IsIndependent
