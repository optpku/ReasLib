/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantBaseChange
public import ReasLib.RingTheory.RingHom.EqLocusBaseChange

/-!
# Affine presentations of invariant base change

This module identifies the object and arrow schemes of invariant base change with spectra of
tensor products and constructs the canonical projection to the original groupoid.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

namespace InvariantBaseChange

end InvariantBaseChange

end AlgebraicGeometry.GroupoidScheme
