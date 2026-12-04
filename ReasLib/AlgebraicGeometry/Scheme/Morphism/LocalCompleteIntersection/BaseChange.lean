/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection

/-!
# Local complete intersections and base change

This module brings together the affine-neighborhood framework for local
complete intersections and the ring-theoretic localization API. It also
re-exports flat morphisms of schemes, including their stability under
base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.LocallyOfType

end AlgebraicGeometry.LocallyOfType
