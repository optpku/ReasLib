/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.CompleteIntersection.Local
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity

/-!
# Complete intersections and purity of the punctured spectrum

This module brings together Krull dimension, the local complete intersection condition, and
purity for the punctured spectrum. The complete intersection condition on a Noetherian local ring
is defined using its maximal-ideal completion. Purity asks whether every finite étale cover of the
punctured spectrum extends, up to isomorphism, over the whole spectrum.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

end AlgebraicGeometry.PuncturedSpectrum
