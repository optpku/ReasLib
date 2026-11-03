/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.QcqsAffine.BaseChange.DerivedHom.Colimit
import ReasLib.CategoryTheory.Sites.Sheafification.Abelian
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 36.35.8: for the base-changed cofinal tail of a directed inverse system of
qcqs schemes with affine transition maps, the canonical cocone of derived Hom types is a
filtered colimit when `K₀` is pseudo-coherent and `L₀` has quasi-coherent cohomology and
locally finite Tor dimension relative to the base. -/

