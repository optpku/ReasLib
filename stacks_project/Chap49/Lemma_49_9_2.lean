/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.DedekindDifferent
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
import StacksCheckRecall

@[expose] public section

noncomputable section

open AlgebraicGeometry
open scoped Algebra.TensorProduct.Right TensorProduct

universe u

/- Lemma 49.9.2: on the affine presentation `Spec B → Spec A` of a flat
quasi-finite morphism of Noetherian schemes for which the Dedekind different is
defined, the different ideal sheaf is the ideal sheaf associated to the Dedekind
different of `A → B`. -/

