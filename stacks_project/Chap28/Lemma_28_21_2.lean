/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Affine
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-!
# Lemma 28.21.2 compatibility entry point

The affine-cover and affine-scheme criteria for local projectivity are owned by
`ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Affine`.
-/

#check
  (AlgebraicGeometry.Scheme.Modules.IsLocallyProjective :
    ∀ {X : Scheme.{u}}, X.Modules → Prop)

/- Lemma 28.21.2: a quasi-coherent scheme module is locally projective exactly when its
sections are projective on the members of some affine open cover. -/

end AlgebraicGeometry.Scheme.Modules
