/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.SeparationDiagram
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Separation conditions for groupoids in algebraic spaces

The relation morphism of a groupoid in algebraic spaces is separated (resp.
locally separated, resp. quasi-separated) if and only if the stabilizer structure
morphism is, if and only if the identity section of the stabilizer is a closed
immersion (resp. an immersion, resp. quasi-compact).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
