/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PseudoDiscrete
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Schemes as formal schemes

The comparison keeps the original scheme space and structure-sheaf rings, equips sections
with pseudo-discrete topology, and keeps the original morphism components.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace

namespace AlgebraicGeometry

namespace FormalScheme

end FormalScheme

namespace Scheme

end Scheme

end AlgebraicGeometry
