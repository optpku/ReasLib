/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion

/-!
# Constant sheaves and torsion abelian sheaves

This module re-exports constant sheaves on a site and the locally torsion property for
sheaves of abelian groups. A sheaf is locally torsion if each section restricts along some
cover to sections of finite additive order.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

end CategoryTheory.Sheaf

end

end
