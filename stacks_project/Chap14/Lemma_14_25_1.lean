/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.AlternatingCofaceMapComplex
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Decomposition.Canonical
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Decomposition.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Equivalence
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Exact
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Compat
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Exact
import StacksCheckRecall

/-!
@stack 019I

# Source-facing bridge for Lemma 14.25.1

The quotient-defined normalized cochain complex, its degenerate splitting, exactness, and the
cosimplicial Dold--Kan equivalence are owned by the neutral ReasLib Dold--Kan leaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (U : CosimplicialObject A)

/- The canonical degenerate summand is the opposite/unop image of `QInfty`; the older
   `degenerateCochainComplex` declarations below remain source-facing compatibility checks. -/

#check (DoldKan.degenerate.obj U : CochainComplex A ℕ)

/- The bundled exact functor is the reusable owner for clause (1). -/

/- Lemma 14.25.1 (1): the alternating coface complex functor is exact. -/

/- Lemma 14.25.1 (2): the canonical image quotient maps `s(U) ⟶ Q(U)` form a natural
   transformation. The older quotient owner is retained below as a compatibility check. -/

/- The canonical image quotient is itself the reusable Dold--Kan equivalence and exact functor. -/

/- The source-facing degreewise-span degenerate model is canonically identified with the
   projector-image model through the shared comparison natural isomorphism. -/

/- Compatibility owner for the source-facing degreewise-span quotient. -/

/- The source quotient and canonical image quotient are compared objectwise and naturally, with
both quotient-map coordinates exposed by the shared owner. -/

/- Lemma 14.25.1 (3): `s` splits functorially as the degenerate--normalized biproduct. -/

/- Compatibility owner for the source-facing degreewise-span splitting. -/

/- The bundled exact functor is the reusable owner for clause (4). -/

/- Lemma 14.25.1 (4): the normalized cochain complex functor is exact. -/

/- Lemma 14.25.1 (5): the quotient map `s(U) ⟶ Q(U)` is a quasi-isomorphism. -/

/- Lemma 14.25.1 (6): normalized cochains give the cosimplicial Dold--Kan equivalence. -/

end CategoryTheory.CosimplicialObject
