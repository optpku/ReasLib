/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus

/-!
# Scheme stalks and scheme-valued points of algebraic spaces

This module re-exports the canonical map from the spectrum of a scheme's stalk to the scheme,
along with its compatibility with morphisms and specialization. It also re-exports the
construction that turns a section of an algebraic space's functor of points over a scheme
into a morphism from that scheme to the algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsIsoStalkMapAt

end IsIsoStalkMapAt

end AlgebraicGeometry.AlgebraicSpace
