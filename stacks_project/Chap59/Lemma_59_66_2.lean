/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantFiltration
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/- Lemma 59.66.2. A finite-type locally constant sheaf of `F_ℓ`-vector spaces on a
connected scheme admits a filtration by constant rank-one sheaves after pullback
along a finite étale morphism of degree prime to `ℓ`. -/

