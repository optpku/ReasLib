/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Integral.Dimension

/-!
# Birational morphisms and Krull dimension

This module gathers the imports on proper morphisms, birationality at generic
points, and Krull dimension for integral morphisms. The birationality import
characterizes a birational morphism by a bijection on generic points of
irreducible components and isomorphisms on their local rings. The dimension
import brings together the ring-theoretic and topological Krull dimension
interfaces for integral morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.ProperBirational

end AlgebraicGeometry.Scheme.Hom.ProperBirational
