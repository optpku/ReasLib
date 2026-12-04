/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Topology.Adic.Hom
public import ReasLib.RingTheory.Topology.FiniteType
public import ReasLib.RingTheory.Topology.FiniteType.Reduction


/-!
# Noetherianity and finite type for topological rings

This module re-exports the definitions of Noetherian rings and adic homomorphisms
of pre-adic rings. It also re-exports two finite type notions: topological finite
type, expressed by a polynomial algebra map in finitely many variables with
dense image, and finite type on reduction, expressed by finite type of the
induced map on quotients by the topological nilradicals of weakly admissible rings.
-/

@[expose] public section

universe u

open TopologicalRing

namespace RingHom

end RingHom

namespace RingHom.IsFiniteTypeOnReduction

end RingHom.IsFiniteTypeOnReduction

namespace Algebra.TopologicallyOfFiniteType

end Algebra.TopologicallyOfFiniteType
