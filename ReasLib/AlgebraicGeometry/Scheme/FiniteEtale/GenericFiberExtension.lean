/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Galois
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Galois.GaloisObjects

/-!
# Finite étale covers and generic fibers

This module re-exports Galois category machinery for finite étale covers
together with scheme fibers and geometric connectedness. It also brings
together normality, smoothness, local Noetherianity, quasi-compactness, and
quasi-separatedness for studying covers on the generic fiber of a family.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

end AlgebraicGeometry.Scheme.FiniteEtale
