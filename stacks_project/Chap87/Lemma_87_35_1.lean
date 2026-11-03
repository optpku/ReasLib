/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.StructureSheaf.Existence

/-!
# Existence of the structure sheaf of a formal algebraic space

Every formal algebraic space admits a sheaf of topological rings on its small
étale site whose underlying sheaf of rings is a structure sheaf: on each affine
étale object `U_red`, the value is the inverse-limit ring of stage global
sections of any directed affine thickening presentation of `U`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

open AlgebraicGeometry.FormalAlgebraicSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 87.35.1: every formal algebraic space has a structure sheaf. -/

/- The topological and underlying-ring identifications can be chosen compatibly
and naturally in morphisms of affine thickening presentations. -/

