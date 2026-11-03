/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation.Pullback
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

/- Lemma 70.3.6: Let `S` be a scheme contained in `Sch_fppf`. Let `E`, `F`,
`G`, `H : (Over S)ᵒᵖ ⥤ Type v`. Let `a : F ⟶ G`, `b : H ⟶ G`, and
`c : G ⟶ E` be transformations of functors. If `c`, `a ≫ c`, and `b ≫ c`
are limit preserving, then `F ×_G H ⟶ E` is limit preserving. -/

