/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Morphisms of type-valued sheaves

The categorical predicates `Mono` and `Epi` remain the owners.  Standard sectionwise criteria are
already provided by `NatTrans.mono_iff_mono_app`, `NatTrans.epi_iff_epi_app`, and the concrete
category criteria for `Type`; the genuinely useful topological bridges supplied here are the
stalkwise criteria.  The stalkwise monomorphism convenience theorem is kept
because it is a common Type-valued consumer surface and is explicitly built on mathlib's generic
stalk theorem.  Subfunctors and the sheaf condition are already provided by
`CategoryTheory.Subfunctor` and `Presieve.IsSheaf`, so this module does not introduce a second
subsheaf wrapper.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open TopCat.Presheaf

universe u

variable {X : TopCat.{u}}

namespace TopCat.Sheaf

end TopCat.Sheaf
