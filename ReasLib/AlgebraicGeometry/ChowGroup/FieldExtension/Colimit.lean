/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FlatBaseChange.Limit
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.FiniteIntermediate
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Compact

/-!
# Chow groups over finite intermediate fields

For a field extension `K / k` and a finite-type `k`-scheme `X`, this module specializes the
continuity diagram and cocone of `AlgebraicGeometry.ChowLimit` to the inverse system of
spectra of finite intermediate fields `K / k' / k`, graded by the constant-zero dimension
functions. For an algebraic extension the resulting cocone is a colimit: Stacks 0FH6 is the
special case of Stacks 0FVQ.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.FieldExtension

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.FieldExtension

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable (X : Over (Spec (CommRingCat.of k))) [Scheme.Hom.FiniteType X.hom]
variable (i : ℤ)

end AlgebraicGeometry.ChowGroup.FieldExtension
