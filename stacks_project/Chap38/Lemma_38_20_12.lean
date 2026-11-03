/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Flattening.InDimensions.Limit
public import ReasLib.AlgebraicGeometry.Scheme.Flattening.InDimensions.Sheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Flattening

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℱ : X.Modules) (n : ℕ)

section

variable [LocallyOfFiniteType f] [ℱ.IsQuasicoherent] [ℱ.IsFiniteType]

/- Lemma 38.20.12 (1): the flat-in-dimensions functor is a sheaf for the fpqc topology. -/

end

section

variable [QuasiCompact f] [LocallyOfFinitePresentation f] [ℱ.IsFinitePresentation]

/- Lemma 38.20.12 (2): if `f` is quasi-compact and locally of finite presentation and `ℱ`
is of finite presentation, the flat-in-dimensions functor preserves directed limits of affine
schemes over `S`. -/

end

end AlgebraicGeometry.Scheme.Flattening
