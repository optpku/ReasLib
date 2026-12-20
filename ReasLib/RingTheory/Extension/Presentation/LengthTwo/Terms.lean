/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# Length-two polynomial terms of an algebra presentation

The polynomial carriers `P0`, `P1`, `P2`, the syzygy module
`Rel`, the generators `x_t`, `y_t`, `z_t`, `v_r`, `w_{t,t'}`, and the face
and degeneracy maps describe a polynomial construction through degree two.
-/

public section

open Algebra
open MvPolynomial

universe u

namespace Algebra.Presentation.LengthTwo

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

noncomputable section

/-- The module of syzygies among the chosen relations `f_t`. -/
@[expose]
abbrev Rel (P : Presentation A B ι σ) : Submodule P.Ring (σ →₀ P.Ring) :=
  LinearMap.ker (Finsupp.linearCombination P.Ring P.relation)

/-- Variables of the length-two polynomial algebra `P2 = A[u_i, y_t, z_t, v_r, w_{t,t'}]`. -/
inductive Vars (P : Presentation A B ι σ) : Type u where
  | u (i : ι) : Vars P
  | y (t : σ) : Vars P
  | z (t : σ) : Vars P
  | v (r : Rel P) : Vars P
  | w (t t' : σ) : Vars P

/-- The degree-zero polynomial algebra `P0 = A[u_i]`. -/
@[expose]
abbrev term0 (P : Presentation A B ι σ) := P.Ring

/-- The degree-one polynomial algebra `P1 = A[u_i, x_t]`. -/
@[expose]
abbrev term1 (P : Presentation A B ι σ) := MvPolynomial (ι ⊕ σ) A

/-- The degree-two polynomial algebra `P2 = A[u_i, y_t, z_t, v_r, w_{t,t'}]`. -/
@[expose]
abbrev term2 (P : Presentation A B ι σ) := MvPolynomial (Vars P) A

/-- The generator `x_t` of `P1`. -/
@[expose]
def x (P : Presentation A B ι σ) (t : σ) : term1 P :=
  X (Sum.inr t)

/-- The face `d0 : P1 → P0` with `d0(u_i) = u_i` and `d0(x_t) = 0`. -/
@[expose]
def faceZero (P : Presentation A B ι σ) : term1 P →ₐ[A] P.Ring :=
  aeval (Sum.elim X (fun _ ↦ 0))

/-- The face `d1 : P1 → P0` with `d1(u_i) = u_i` and `d1(x_t) = f_t`. -/
@[expose]
def faceOne (P : Presentation A B ι σ) : term1 P →ₐ[A] P.Ring :=
  aeval (Sum.elim X P.relation)

/-- The degeneracy `s0 : P0 → P1` with `s0(u_i) = u_i`. -/
@[expose]
def degeneracyZero (P : Presentation A B ι σ) : P.Ring →ₐ[A] term1 P :=
  rename Sum.inl

/-- The matching triple `y_t = (x_t, x_t, f_t)`. -/
@[expose]
def y (P : Presentation A B ι σ) (t : σ) : term1 P × term1 P × term1 P :=
  (x P t, x P t, degeneracyZero P (P.relation t))

/-- The matching triple `z_t = (0, x_t, x_t)`. -/
@[expose]
def z (P : Presentation A B ι σ) (t : σ) : term1 P × term1 P × term1 P :=
  (0, x P t, x P t)

/-- The third matching coordinate `∑ r_t x_t` of a syzygy `r ∈ Rel`. -/
@[expose]
def v (P : Presentation A B ι σ) (r : Rel P) : term1 P :=
  Finsupp.linearCombination (term1 P) (fun t : σ ↦ x P t)
    (r.1.mapRange (degeneracyZero P : P.Ring → term1 P) (map_zero (degeneracyZero P)))

/-- The third matching coordinate `x_t x_{t'} - f_t x_{t'}`. -/
@[expose]
def w (P : Presentation A B ι σ) (t t' : σ) : term1 P :=
  x P t * x P t' - degeneracyZero P (P.relation t) * x P t'

/-- The assignment of `P2`-generators determining `d_i : P2 → P1`. -/
private def faceTwoVal (P : Presentation A B ι σ) (i : Fin 3) : Vars P → term1 P
  | .u a => X (Sum.inl a)
  | .y t => if i = 2 then degeneracyZero P (P.relation t) else x P t
  | .z t => if i = 0 then 0 else x P t
  | .v r => if i = 2 then v P r else 0
  | .w t t' => if i = 2 then w P t t' else 0

/-- The faces `d0, d1, d2 : P2 → P1` determined by the matching assignment. -/
def faceTwo (P : Presentation A B ι σ) (i : Fin 3) : term2 P →ₐ[A] term1 P :=
  aeval (faceTwoVal P i)

/-- The degeneracies `s0, s1 : P1 → P2` with `s0(x_t) = y_t` and `s1(x_t) = z_t`. -/
@[expose]
def degeneracyOne (P : Presentation A B ι σ) (j : Fin 2) : term1 P →ₐ[A] term2 P :=
  aeval (Sum.elim (fun a ↦ X (.u a))
    (fun t ↦ if j = 0 then X (.y t) else X (.z t)))

namespace Triple

/-- Compatibility of a triple `(g0, g1, g2)` in `P1^3` for the degree-two matching
object of the `1`-truncated object: `d0(g0) = d0(g1)`, `d1(g0) = d0(g2)`, and
`d1(g1) = d1(g2)`. -/
@[expose]
def Compatible (P : Presentation A B ι σ) (g0 g1 g2 : term1 P) : Prop :=
  faceZero P g0 = faceZero P g1 ∧
    faceOne P g0 = faceZero P g2 ∧
    faceOne P g1 = faceOne P g2

end Triple

/-- The joint face map `(d0, d1) : P1 → P0 × P0`. -/
@[expose]
def toProd (P : Presentation A B ι σ) : term1 P →ₐ[A] P.Ring × P.Ring :=
  AlgHom.prod (faceZero P) (faceOne P)

end

end Algebra.Presentation.LengthTwo
