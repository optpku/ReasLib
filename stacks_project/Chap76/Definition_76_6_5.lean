/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.NormalCone
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

/- Definition 76.6.5 (1): The normal cone of an immersion `i : Z ⟶ X` of algebraic
spaces over `S` is the relative spectrum over `Z` of the total conormal algebra. -/

/- Definition 76.6.5 (2): The normal bundle of an immersion `i : Z ⟶ X` of algebraic
spaces over `S` is the relative spectrum over `Z` of the symmetric algebra of its
conormal sheaf. -/

