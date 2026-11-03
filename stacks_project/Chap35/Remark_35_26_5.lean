/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtSource.AffineDescent
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.MorphismProperty

/- Remark 35.26.5 (1): for smooth locality on the source, descent along surjective
affine morphisms need only be assumed for standard smooth morphisms. -/

/- Remark 35.26.5 (2): for syntomic locality on the source, descent along surjective
affine morphisms need only be assumed for standard syntomic morphisms. -/

/- Remark 35.26.5 (3): for étale locality on the source, descent along surjective
affine morphisms need only be assumed for standard étale morphisms. -/

end AlgebraicGeometry.Scheme.MorphismProperty
