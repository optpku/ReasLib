/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.DerivedInverseSystem
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.BaseChange

universe u

/- Lemma 59.86.4: for a directed inverse system of cartesian étale squares,
stagewise canonical derived base-change isomorphisms imply the corresponding
isomorphism for the limit square after pulling back a bounded-below coefficient
from a chosen stage. -/

