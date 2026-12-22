/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.Finite
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Degreewise

/-!
# Internal nerve of a groupoid scheme

A groupoid scheme `(U, R, s, t, c, e, i)` over `S` determines a 2-truncated simplicial object
in `Over S` with terms `U`, `R`, and `pullback s t`, and the associated simplicial scheme is the
2-coskeleton of that truncation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The recursive n-fold fibre product of `R` over `(s, t)`, together with the
later-first projections onto `R`. -/
def composableWithπ {S : Scheme.{u}} (G : GroupoidScheme S) :
    (n : ℕ) → Σ' (X : Over S), Fin n → (X ⟶ G.R)
  | 0 => ⟨G.U, fun i => nomatch i⟩
  | 1 => ⟨G.R, fun _ => 𝟙 G.R⟩
  | n + 2 =>
      let prev := composableWithπ G (n + 1)
      let rest := prev.2 ⟨0, Nat.succ_pos n⟩ ≫ G.t
      ⟨pullback G.s rest, fun i =>
        if h : i.1 = 0 then pullback.fst G.s rest
        else pullback.snd G.s rest ≫ prev.2 (Fin.subNat 1 i (Nat.pos_of_ne_zero h))⟩

/-- The n-fold fibre product `R ×_{s,U,t} ⋯ ×_{s,U,t} R` with `n` factors, as an object over `S`.
The `0`-fold product is `U` and the `1`-fold product is `R`. -/
def composable {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) : Over S :=
  (composableWithπ G n).1

/-- The later-first family of projections from the n-fold fibre product onto `R`. Index `0` is the
later-most factor. -/
def composableπ {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) :
    Fin n → (composable G n ⟶ G.R) :=
  (composableWithπ G n).2

/-- The vertices of the n-simplex of composable arrows, numbered from source to target. -/
def composable.vertex {S : Scheme.{u}} (G : GroupoidScheme S) (n : ℕ) (i : Fin (n + 1)) :
    composable G n ⟶ G.U :=
  match n, i with
  | 0, _ => 𝟙 G.U
  | n + 1, i =>
      if (i : ℕ) = n + 1 then
        composableπ G (n + 1) ⟨0, Nat.succ_pos n⟩ ≫ G.t
      else
        composableπ G (n + 1) ⟨n - (i : ℕ), Nat.lt_succ_of_le (Nat.sub_le n i)⟩ ≫ G.s

namespace degreeZero

end degreeZero

namespace degreeOne

end degreeOne

namespace degreeTwo

end degreeTwo

end AlgebraicGeometry.GroupoidScheme
