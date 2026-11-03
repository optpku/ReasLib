/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Blowup

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.IsBlowup
open AlgebraicGeometry.BivariantClass
open Scheme.Hom.VirtualNormalBundle

noncomputable section

universe u

/- Lemma 42.59.11 (Blow up formula)
For a blowup along a regular closed center in Situation 42.7.1, if its Gysin map
exists, its restriction to the exceptional square is the top Chern class of the
dual kernel of the canonical conormal map composed with exceptional flat pullback.
-/

