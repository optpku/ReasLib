/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Affine
import StacksCheckRecall

open CategoryTheory RingedSpace.Hom.IsFlat
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 37.59.7 (1): a quasi-coherent derived object is relatively
`m`-pseudo-coherent exactly when its derived sections are relatively `m`-pseudo-coherent on
the members of affine covers of the inverse images of one affine cover of the base. -/

/- Lemma 37.59.7 (2): relative `m`-pseudo-coherence of a quasi-coherent derived object is
equivalent to relative `m`-pseudo-coherence of its derived sections on every compatible pair
of affine opens. -/

