/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.SmoothCompactification
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.56.1: a separated finite-presentation morphism whose fibre over a generic point
of an irreducible component has dimension at most one admits, after shrinking around that point
and making a finite, surjective, universally injective base change, a finite smooth covering
diagram by families admitting proper smooth compactifications with geometrically connected
fibres of dimension at most one. The covering is generically a thickening on a fibrewise dense
open subscheme. -/

