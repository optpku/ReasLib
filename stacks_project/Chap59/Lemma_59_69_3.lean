/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.AffineCurve
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.AssociatedModule
open SheafOfModules.RingedSite

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] [IsAffine X.left]
variable (n : ℕ)
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable (Xbar : SchemeOverField k) [Curve Xbar] [Smooth Xbar.hom] 
variable  [IsOpenImmersion j]

variable (g r : ℕ) 

variable (h_pos : 0 < n) (h_n : IsUnit (n : k)) (q : ℕ) (hq : 2 ≤ q)

/- Lemma 59.69.3 (1) -/

/- Lemma 59.69.3 (2) -/

/- Lemma 59.69.3 (3) -/

