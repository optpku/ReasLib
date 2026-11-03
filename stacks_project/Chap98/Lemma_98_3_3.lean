/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.TwoFibreProduct

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver.Predeformation
open scoped Bicategory

universe u

/- Lemma 98.3.3: A two-fibre product of categories fibred in groupoids induces a
fibre product of their predeformation categories at the images of a residue object. -/

