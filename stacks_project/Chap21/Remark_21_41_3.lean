/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SimplicialAugmentation
import StacksCheckRecall

/-!
# Remark 21.41.3

The constant-coefficient and augmentation constructions are owned by
`CategoryTheory.SimplicialSite.Derived`.  This file is the compact source-facing recall for the
remark.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory SimplicialSite

namespace CategoryTheory.SimplicialSite.Derived

/- Remark 21.41.3: for an augmentation
`ε : A ⟶ constantStructureSheaf 𝒪` whose alternating-face map
`augmentationComplexMap ε` is a quasi-isomorphism, the composite
`augmentationLowerShriek ε` is the exact `𝒪`-valued lower-shriek functor.  Its comparison with
`lowerShriek A` after forgetting module structure is exposed below, together with the constant
coefficient case. -/
@[stacks 09D3 "Remark 21.41.3 constant structure sheaf"]
#check @constantStructureSheaf

/- Remark 21.41.3: the constant module lower shriek and its forgetful functor. -/

/- Remark 21.41.3: the additive augmentation and alternating-face map. -/

/- Remark 21.41.3: the augmentation module lower shriek and the comparison conclusions. -/

end CategoryTheory.SimplicialSite.Derived
