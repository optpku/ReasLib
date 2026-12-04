/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Regular immersions and syntomic morphisms

This module re-exports the scheme API for regular immersions, including the
description of a regular immersion as a regular closed immersion into an open
subscheme of the target. It also re-exports the smooth and syntomic morphism
framework. Smooth morphisms are syntomic by using standard smooth affine
neighborhoods.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
