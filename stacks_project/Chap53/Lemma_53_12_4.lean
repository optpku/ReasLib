/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.RiemannHurwitz
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Curve
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry BigOperators

universe u

/- Lemma 53.12.4 (1): for the Riemann--Hurwitz setup, the genus correction is the sum over
closed points of the multiplicities of the Kähler different, weighted by residue field degrees. -/

/- Lemma 53.12.4 (2): the multiplicity of the Kähler different equals the length of the stalk of
the relative differential module over the local ring. -/

/- Lemma 53.12.4 (3): the multiplicity at a closed point is at least the ramification index minus
one, where the index is computed from the induced local-ring map. -/

/- Lemma 53.12.4 (4): equality in the ramification bound holds exactly when the residue-field
extension is separable and the ramification index is prime to every characteristic of the target
residue field. -/

