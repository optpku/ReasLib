/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Hypercovering.ModuleDescent

/-!
# Lemma 85.20.1

Pullback along a hypercovering of an object is fully faithful, with essential
image the cartesian modules and quasi-inverse the augmentation direct image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

open RingedSite.Hypercovering
open SemiRepresentableFamily
  (OverSite     overMap)

variable (U : X) 
variable [UnivLE.{max ι u v, w}]

/- Lemma 85.20.1
Pullback identifies modules over the restricted structure sheaf with cartesian
modules on the total site; direct image is the quasi-inverse. -/

