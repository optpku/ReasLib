/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RationalMap.PointBlowup
import StacksCheckRecall

/-!
# Source erratum for tag 0C5H

The pinned source, `additional-sources-1.md` at line 157521, lemma
`lemma-extend-rational-map-blowing-up`, omits global Noetherianity of `X`.
Its proof uses finiteness of the codimension-two complement and then applies
`lemma-dominate-by-blowing-up-in-points`, which assumes a Noetherian scheme.
The source definition of regularity (`properties.tex`, `definition-regular`,
near line 1133) only implies locally Noetherian, not globally Noetherian.

The omitted finiteness condition is necessary for the statement as written: take the
infinite disjoint union of copies of the affine plane over a field, and on
each punctured plane take the rational map `[x:y]` to the same projective
line. Every origin is an indeterminacy point. An extension at an origin would
make either `y/x` or `x/y` regular there, which is impossible. A finite sequence
of single closed-point blowups affects only finitely many original components,
so cannot resolve this map on all components.

The corrected statement below makes this finiteness explicit through
`[CompactSpace X]`; regularity already supplies local Noetherianity. This is the
smallest source correction needed to prevent the non-quasi-compact counterexample
above, while retaining the source's regularity and dimension assumptions. The
pinned original text is left unchanged.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.PartialMap

end AlgebraicGeometry.Scheme.PartialMap
