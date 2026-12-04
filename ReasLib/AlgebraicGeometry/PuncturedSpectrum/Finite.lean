/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Depth

/-!
# Finite morphisms over punctured spectra

This module brings together finite morphisms of schemes, the punctured spectrum
of a local ring as an open subscheme, and module depth defined by regular
sequences. These are the ingredients for studying finite morphisms over the
complement of the closed point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry ENat

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
