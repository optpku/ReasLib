/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.RationalMap.PseudoMorphism
import StacksCheckRecall

universe u

/- Remark 29.49.14 (1): a pseudo-partial map from `X` to `Y` consists of a
scheme-theoretically dense open subscheme of `X` and a morphism from it to `Y`. -/
@[stacks 01RX] #check
  (AlgebraicGeometry.Scheme.PseudoPartialMap.mk :
    ∀ {X Y : AlgebraicGeometry.Scheme.{u}} (domain : X.Opens),
      AlgebraicGeometry.schemeTheoreticallyDense domain →
        (domain.toScheme ⟶ Y) → AlgebraicGeometry.Scheme.PseudoPartialMap X Y)

/- Remark 29.49.14 (2): agreement on a scheme-theoretically dense common open
subscheme is an equivalence relation on pseudo-partial maps. -/

/- Remark 29.49.14 (3): every pseudo-morphism is represented by a pseudo-partial map. -/

/- Remark 29.49.14 (4): for a reduced source, pseudo-morphisms and ordinary
rational maps are in bijection. -/

