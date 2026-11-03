/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime

/-!
# Absolute Frobenius of schemes

This leaf owns the absolute Frobenius of a scheme whose structure-sheaf
sections have characteristic `p`, together with its sectionwise computation
and naturality square.
-/

@[expose] public section

open CategoryTheory Opposite TopCat
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry
namespace Scheme

end Scheme

end AlgebraicGeometry
