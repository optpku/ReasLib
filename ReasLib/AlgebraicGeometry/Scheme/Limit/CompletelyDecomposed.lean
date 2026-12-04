/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CompletelyDecomposed

/-!
# Completely decomposed morphisms and affine transition limits

This module re-exports the theory of limits of schemes with affine transition maps
and the definition of a completely decomposed family. In such a family, every
canonical residue-field point of the target lifts through some member. A single
morphism is completely decomposed when its singleton family has this property.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

end AlgebraicGeometry.Scheme.Limit
