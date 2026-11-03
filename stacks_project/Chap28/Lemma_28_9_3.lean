/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Locality
public import ReasLib.RingTheory.Regular.Local
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

variable (X : Scheme.{u})

/- Lemma 28.9.3 (1): a scheme is regular if and only if the section ring of every affine open is
Noetherian and regular, as expressed by `IsRegularRing`. -/

/- Lemma 28.9.3 (2): a scheme is regular if and only if it has an affine open cover whose section
rings are Noetherian and regular, as expressed by `IsRegularRing`. -/

/- Lemma 28.9.3 (3): a scheme is regular if and only if it has an open cover whose associated
open subschemes are regular. -/

/- Lemma 28.9.3 (4): every open subscheme of a regular scheme is regular. -/

