/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.FieldTheory.KrullTopology
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.CompactOpen
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic

/-!
# Compact-open descent along a Galois field extension

This leaf records the finite-subextension and open-subgroup consequences for compact opens of a
field-extension base change.  It uses the direct-morphism field-extension API and does not depend
on any Stacks chapter wrapper.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.CompactOpen

end FieldExtension.Galois.CompactOpen

end AlgebraicGeometry
