/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction.VersalAt
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupoidsOver

universe u

/- Situation 98.24.2: let S be a locally Noetherian scheme and let X be a
category fibred in groupoids over (Sch/S)_fppf with (RS*), so that the functor
T_x(-) is available. Let U = Spec(A) be affine of finite type over S, mapping
into an affine open Spec(Λ), and let x be an object of X over U. Dual
obstruction data at this x consists of a complex K of A-modules, an
isomorphism T_x(-) ≅ H^1(K ⊗^L_A -), and obstruction classes
o_x(A') ∈ H^2(K ⊗^L_A I) for deformation situations (x, A' → A), natural in
square-zero extensions of A and vanishing if and only if x
lifts. Infinitesimal automorphisms Inf_x ≅ H^0(K ⊗^L_A -) are deliberately
omitted. Lean records this situation as DualObstruction. -/

