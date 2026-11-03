/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.BaseChange
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 29.36.17 (1): in a cartesian square of schemes, the étale locus of the base-changed
morphism is the inverse image of the original étale locus when the original morphism is flat and
locally of finite presentation. -/

/- In the second case, the original morphism is locally of finite presentation and the base
morphism is flat. -/

