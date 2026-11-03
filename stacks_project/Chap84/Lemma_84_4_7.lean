/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived.ProperBaseChange
import StacksCheckRecall

/-!
# Lemma 84.4.7

Proper base change on `D⁺` for algebraic spaces with locally torsion cohomology.
-/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry.AlgebraicSpace

universe u v

section

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Adjunction.Derived.Plus.right` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `smallEtaleDerivedBaseChangeHom`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 84.4.7. For a cartesian square of algebraic spaces with proper vertical map,
the canonical derived base-change map is an isomorphism on every bounded-below object
with locally torsion cohomology. -/

end
