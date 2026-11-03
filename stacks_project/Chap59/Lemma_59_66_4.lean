/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantFiltration
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/- Lemma 59.66.4: a finite-type locally constant module sheaf annihilated by a
positive prime power admits a constant finite-module filtration after a finite étale
pullback of degree prime to that prime on an irreducible geometrically unibranch scheme. -/

