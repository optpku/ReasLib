/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.ClosedSubspace
import StacksCheckRecall

/-!
# Lemma 71.16.1

A closed subspace of relative Proj with quasi-compact structure morphism π
is relative Proj of the quotient by the canonical restricted-twist kernel.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open SheafOfModules.RingedSite

universe u

/- Lemma 71.16.1
Let `S` be a scheme, `X` an algebraic space over `S`, and `𝒜` a quasi-coherent
graded `𝒪_X`-algebra. Let `π : P = underline{Proj}_X(𝒜) ⟶ X` be the relative
Proj of `𝒜`, and let `i : Z ⟶ P` be a closed subspace. Denote `I ⊂ 𝒜` the
kernel of the canonical map `𝒜 ⟶ ⊕_{d ≥ 0} π_* ((i_* 𝒪_Z)(d))`. If `π` is
quasi-compact, then there is an isomorphism `Z = underline{Proj}_X(𝒜 / I)`. -/

