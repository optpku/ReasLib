/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.CompletionAlong
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes

/-!
# Affine properties of completion along a closed subset

Completion preserves affineness, McQuillan and Noetherian properties. It preserves
countable indexing and adic* when the complement of the closed subset is compact.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace (Points)

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.Recompletion

end AlgebraicGeometry.FormalAlgebraicSpace.Recompletion
