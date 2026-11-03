/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Colimits of directed submodule families

This leaf packages the canonical filtered diagram of a directed family of
submodules and its union cocones.  It is independent of ideal powers: a
specialized filtration supplies the family and its monotonicity. The universal
properties require the index order itself to be directed; directedness of the
image family alone does not ensure compatibility between incomparable indices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v

namespace Submodule

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι]

section UniversalProperty

end UniversalProperty

end Submodule
