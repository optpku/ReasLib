/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Henselian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Proper morphisms and Henselian rings

This module brings together the theories of proper and finite type morphisms of schemes
and of Henselian rings. The reexports include the finite type criterion in terms of
quasi-compactness and local finite type, and the lifting of simple roots from the
residue field of a Henselian local ring.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
