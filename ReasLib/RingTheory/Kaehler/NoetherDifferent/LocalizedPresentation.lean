/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree.RankOne
public import ReasLib.RingTheory.RingHom.Syntomic.LocalCompleteIntersection
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication.Koszul
public import ReasLib.RingTheory.Kaehler.NoetherDifferent

/-!
# Noether differents and local complete intersections

This module re-exports the Noether different, defined by mapping the annihilator
of the diagonal ideal along tensor-square multiplication. It brings this
definition together with quasi-finiteness, local complete intersection
presentations, and Koszul regularity for tensor-square multiplication. It also
makes available change of rings for modules and results on rank-one free modules.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.LocalizedPresentation

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.QuasiFinite A B]

end Algebra.LocalizedPresentation
