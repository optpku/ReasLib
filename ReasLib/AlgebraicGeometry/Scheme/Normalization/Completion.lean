/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.RingTheory.AdicCompletion.Noetherian

/-!
# Normalization and adic completion

This module brings together prerequisites for normalizing locally
Noetherian schemes, finite morphisms, and the open complement of the
closed point in the spectrum of a local ring. It also re-exports
quasi-separatedness for locally finite type morphisms over locally
Noetherian bases and the ring-theoretic results on Noetherian adic
completions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization

end AlgebraicGeometry.Scheme.Normalization
