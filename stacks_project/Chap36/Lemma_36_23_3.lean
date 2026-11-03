/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.AffineBase
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.RelativeFlat
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 36.23.3: for a finite affine open cover with affine nonempty finite intersections, the
total ordinary Čech complex of a bounded coefficient-linear complex with relatively flat
quasicoherent terms is K-flat over the affine base ring. -/

