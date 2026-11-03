/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.SectionComponent.Neighborhood

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry Topology

universe u

/- Lemma 37.29.5: for a flat finitely presented morphism with a section and a
geometrically reduced fibre over `y`, the component locus is a neighbourhood of
the section-selected component of that fibre. -/

