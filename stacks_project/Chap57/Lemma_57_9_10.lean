/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.KernelBounds
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.ModuleDerived

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

variable {k : Type u} [Field k]

/- Lemma 57.9.10 (1): the zero-dimensional test bounds imply the two-interval bounds
for every perfect kernel stage. -/

/- Lemma 57.9.10 (2): the zero-dimensional test transition isomorphisms imply
central cohomology isomorphisms for the kernel transitions once `n > 2m`. -/

/- Lemma 57.9.10 (3): over smooth schemes the perfect kernel stages eventually split
into a fixed central summand and shifted lower summands, compatibly with the transitions. -/

end AlgebraicGeometry.Scheme.FourierMukai
