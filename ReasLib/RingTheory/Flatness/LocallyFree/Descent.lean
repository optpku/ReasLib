/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.Flat.FaithfullyFlat.Projective
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Local freeness and faithfully flat descent

This module re-exports local freeness on standard open covers, including finite local freeness
and its constant-rank form. It also brings together the interfaces for faithfully flat ring
maps, projective modules, and finitely presented modules used in descent.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.LocallyFree

end Module.LocallyFree
