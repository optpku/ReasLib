/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.NaiveObstructionTheory
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupoidsOver DerivedCategory

universe u

/- Definition 98.23.5: let S be a locally Noetherian base and let X be a
category fibred in groupoids over (Sch/S)_fppf satisfying (RS*). A naive
obstruction theory assigns, to every S-algebra A such that Spec(A) ⟶ S factors
through an affine open Spec(Λ) ⊂ S and every object x of X over Spec(A), a
complex E_x in D⁻(A) and a map ξ_x : E_x ⟶ NL{A⁄Λ}; isomorphisms of functors
Inf_x ≅ Ext^{-1}_A(E_x, -) and T_x ≅ Ext^0_A(E_x, -); and functoriality maps
E_x ⟶ E_y in D(A) along A → B with y = x|_Spec(B). These data make diagram (i)
commute, compose, match the maps of Remark 98.21.3, send ξ_x composed with
NL ⟶ Ω to the canonical element of T_x(Ω[A⁄Λ]), and detect lifts of a
deformation situation (x, A' → A) by vanishing of
E_x ⟶ NL{A⁄Λ} ⟶ NL{A⁄A'}. -/

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

