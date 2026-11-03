/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.Separation
import StacksCheckRecall

/-!
# Separation properties of group algebraic spaces

The structure morphism of a group algebraic space is separated (resp.
quasi-separated, resp. locally separated) if and only if the identity
section is a closed immersion (resp. quasi-compact, resp. an immersion).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

noncomputable section

universe u

/- Lemma 78.6.1 (1): let `S` be a scheme, let `B` be an algebraic space over `S`,
and let `G` be a group algebraic space over `B`. Then `G.X.hom` is separated if
and only if the identity section `η[G.X].left` is a closed immersion. -/

/- Lemma 78.6.1 (2): let `S` be a scheme, let `B` be an algebraic space over `S`,
and let `G` be a group algebraic space over `B`. Then `G.X.hom` is quasi-separated
if and only if the identity section `η[G.X].left` is quasi-compact. -/

/- Lemma 78.6.1 (3): let `S` be a scheme, let `B` be an algebraic space over `S`,
and let `G` be a group algebraic space over `B`. Then `G.X.hom` is locally
separated if and only if the identity section `η[G.X].left` is an immersion. -/

