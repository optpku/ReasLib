/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AlphaP
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Smooth

/-!
# Frobenius and smooth morphisms

This module collects the properties of absolute and relative Frobenius used
alongside smooth and syntomic morphisms. It also exports `α_p`-covers, which
are locally obtained by adjoining a `p`-th root, and their local finite
compositions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
