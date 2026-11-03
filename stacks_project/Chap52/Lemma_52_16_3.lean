/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.Affine
public import stacks_project.Chap52.Lemma_52_16_3_Instances
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme AlgebraicGeometry.RingedSpace

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

/- Lemma 52.16.3 (1): the five algebraization conditions for a coherent formal
module on `U` are equivalent. -/

/- Lemma 52.16.3 (2): completion on `X` followed by restriction to `U`
implies extension to a coherent formal module on `X`. -/

/- Lemma 52.16.3 (3): if `A` is `S.I`-adically complete, extension to `X`
implies completion on `X` followed by restriction to `U`. -/

end AlgebraicGeometry.AffineAlgebraizationSetup
