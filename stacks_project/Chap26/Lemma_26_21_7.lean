/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated.AffineCriterion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Lemma 26.21.7 (1): affine opens over a common affine target have affine intersection under a
separated morphism. -/

/- Lemma 26.21.7 (2): the absolute section-tensor comparison is surjective. -/

/- The relative pushout comparison is the canonical algebraic owner behind the criterion. -/
#check Scheme.Hom.HasCommonAffineTarget
#check Scheme.Hom.CommonAffineTarget

#check Scheme.Hom.CommonAffineTarget.swap

/- Lemma 26.21.7 (3): the source-facing affine-neighborhood conditions characterize
separatedness. -/

