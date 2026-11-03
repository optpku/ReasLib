/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Rank.Generic
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory

/- Lemma (0HAJ) (1): On an integral scheme, generic cardinal rank is
multiplicative for tensor products of quasi-coherent modules. -/

/- Lemma (0HAJ) (2): On an integral scheme, generic cardinal rank is
multiplicative for internal sheaf Hom when the source is finitely presented
and the target is quasi-coherent. Finite presentation already implies
quasi-coherence of the source. -/

