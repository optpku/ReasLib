/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.H.V
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open Scheme.Over
open Extension

universe u w

/- Remark 61.10.4 (1): if `S` lies in a big site `Sch_h` and `F` is an
h-sheaf of sets on `(Sch/S)_h` such that `F(T) = colim F(T_i)` whenever
`T = lim T_i` is a directed limit of affine schemes in `(Sch/S)_h`, then
`F` extends uniquely to a functor `F'` on all schemes over `S` such that
(a) `F'` is an h-sheaf and (b) `F'` is limit preserving.
See More on Flatness, Lemma 38.35.4. -/

/- Remark 61.10.4 (2): in this situation the unique h-sheaf limit-preserving
extension `F'` satisfies the sheaf property for the V topology.
See Lemma 61.10.3. -/

