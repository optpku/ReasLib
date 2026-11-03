/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PseudoTorsor.Morphism
import StacksCheckRecall

/-!
# Unramified and locally quasi-finite pseudo-torsors
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace

/- Lemma 78.9.5 (1): let `S` be a scheme, let `B` be an algebraic space over `S`,
let `G` be a group algebraic space over `B`, and let `X` be a pseudo `G`-torsor
over `B`. If `G` and `X` are locally of finite type over `B` and `G.X.hom` is
unramified, then `X.X.hom` is unramified. -/

/- Lemma 78.9.5 (2): let `S` be a scheme, let `B` be an algebraic space over `S`,
let `G` be a group algebraic space over `B`, and let `X` be a pseudo `G`-torsor
over `B`. If `G` and `X` are locally of finite type over `B` and `G.X.hom` is
locally quasi-finite, then `X.X.hom` is locally quasi-finite. -/

end AlgebraicGeometry.GroupAlgebraicSpace
