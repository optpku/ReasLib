/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.Basic
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DifferentialGradedCategory

noncomputable section

universe u v

namespace DifferentialGradedBimodule.Tensor.Derived

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, v} R}

/-
Lemma 24.28.7 (tag 0FTL): invertibility of the canonical derived-to-ordinary relative tensor
comparison implies invertibility of the canonical comparison from successive derived tensor
functors to tensoring by the relative tensor bimodule.  The algebraic DG owner exposes the
ordinary comparison, the natural transformation, its factorization, and the resulting
isomorphism separately.  The ringed-site specialization remains to be built.
-/

end DifferentialGradedBimodule.Tensor.Derived
