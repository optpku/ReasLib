/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Leray.SourceScalars
import StacksCheckRecall

@[expose] public section

/-!
# Source scalars on the Leray spectral sequence

The reusable owner separates the module-valued Leray realization from its underlying additive
comparison.  The comparison is a morphism of spectral sequences and is invertible from `E₂`
onward, so compatibility with differentials and successive-page identifications is part of the
API rather than an unstructured family of objectwise isomorphisms.
-/

/- Remark 20.13.5: for a module sheaf, the Leray spectral sequence carries a
`Γ(X, 𝒪_X)`-module structure, and forgetting that structure recovers the ordinary Leray spectral
sequence from the second page onward. -/

/- The bounded-below derived form is the reusable generalization of the source statement. -/

/- The source scalar ring comes from the canonical intermediate ringed space
`(Y, f_* 𝒪_X)` and is canonically identified with `Γ(X, 𝒪_X)`. -/
#check @AlgebraicGeometry.RingedSpace.Hom.PushforwardStructure.target
#check @AlgebraicGeometry.RingedSpace.Hom.PushforwardStructure.lift

/- The linear Leray realization is independently reusable before specializing the target
structure sheaf. -/

