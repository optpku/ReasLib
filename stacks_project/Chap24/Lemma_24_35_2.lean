/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.TensorProduct.Derived.Interleaving
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u x v w

namespace DifferentialGradedModule.InverseSystem

variable {R : Type u} [CommRing R]

variable {K K' : DerivedCategory (ModuleCat.{max v w} R)}

/- Lemma 24.35.2 (tag 0GZI): derived pro-isomorphic ordinary left DG-module systems have
noncanonically isomorphic chosen derived limits after stagewise relative derived tensor with
every object of `D(ℕ, A)`. -/

end DifferentialGradedModule.InverseSystem
