/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated
import StacksCheckRecall

/-!
# Modules associated to modules over global scalars

The reusable construction and all six clauses of Lemma 17.10.5 are owned by
`RingedSpace.Module.Associated`; this chapter file is a source correspondence only.
-/

@[expose] public section

namespace AlgebraicGeometry

open RingedSpace.Module

/- Lemma 17.10.5 (01BH) (1): a cokernel of free module sheaves obtained from a free presentation
of `M` is canonically isomorphic to the module sheaf associated to `M`. -/

/- Lemma 17.10.5 (01BH) (2): the sheafification of `U ↦ O_X(U) ⊗_R M` is canonically isomorphic
to the module sheaf associated to `M`. -/

/- Lemma 17.10.5 (01BH) (3): an associated module sheaf is quasi-coherent. -/

/- Lemma 17.10.5 (01BH) (4): associated modules form a functor to quasi-coherent module sheaves
which preserves arbitrary colimits. -/

/- Lemma 17.10.5 (01BH) (5): the stalk of an associated module sheaf is naturally extension of
scalars to the local ring. -/

/- Lemma 17.10.5 (01BH) (6): the associated-module functor is left adjoint to global sections
with scalars restricted along `R → Γ(X, O_X)`. -/

end AlgebraicGeometry
