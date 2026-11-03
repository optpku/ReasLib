/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.GenericallyFinite
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Remark 29.51.10 (1): target-local generic finiteness means that every fiber over a generic
point of the target is finite. -/

/- Remark 29.51.10 (2): source-local generic finiteness means that the morphism is locally
quasi-finite on some dense open subscheme of the source. -/

/- Remark 29.51.10 (3): a quasi-compact, locally finite type morphism that is generically finite
on the source is generically finite on the target when the target has finitely many irreducible
components on quasi-compact opens. -/

