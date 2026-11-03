/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.MultiplicityOneIntersection

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open Scheme.IdealSheafData
open scoped AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : SchemeOverField k) [Variety X] [Scheme.Regular X.left]
  (r s : ℕ) (Y Z : X.left.IdealSheafData)

/- Lemma 43.17.2 (1): a multiplicity-one component of the scheme-theoretic
intersection has coefficient one in the product of the associated cycles. -/

/- Lemma 43.17.2 (2): the left closed subscheme is nonsingular at the generic
point of the multiplicity-one intersection component. -/

/- Lemma 43.17.2 (3): the right closed subscheme is nonsingular at the generic
point of the multiplicity-one intersection component. -/

/- Lemma 43.17.2 (4): the selected component of the left associated cycle has
coefficient one. -/

/- Lemma 43.17.2 (5): the selected component of the right associated cycle has
coefficient one. -/

/- Lemma 43.17.2 (6): the selected intersection component is not contained in
any other component occurring in the left associated cycle. -/

/- Lemma 43.17.2 (7): the selected intersection component is not contained in
any other component occurring in the right associated cycle. -/

