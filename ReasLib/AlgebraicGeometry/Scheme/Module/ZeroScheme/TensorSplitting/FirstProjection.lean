/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.TensorSplitting
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle

/-!
# Geometry of the first projection of a tensor-section splitting

The first factor zero scheme in a tensor-section splitting is a line bundle
over the original zero scheme. This file records the geometric properties of
its projection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.TensorSectionSplitting

variable {Y : Scheme.{u}} {L₁ L₂ : Y.Modules}

end AlgebraicGeometry.Scheme.TensorSectionSplitting
