/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Deformation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

variable {X X' Y Y' S S' : Scheme.{u}}
variable {iX : X ⟶ X'} {iY : Y ⟶ Y'} {iS : S ⟶ S'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}
variable {pX : X ⟶ S} {pX' : X' ⟶ S'} {pY : Y ⟶ S} {pY' : Y' ⟶ S'}
variable [thickeningX : IsThickening iX] [thickeningY : IsThickening iY]
variable [thickeningS : IsThickening iS] [finiteTypeY' : LocallyOfFiniteType pY']
variable [flatX' : Flat pX'] [finitePresentationX' : LocallyOfFinitePresentation pX']
variable (sq : CommSq f iX iY f')
variable (triangle : f ≫ pY = pX) (triangle' : f' ≫ pY' = pX')
variable (pullbackX : IsPullback pX iX iS pX') (pullbackY : IsPullback pY iY iS pY')
variable (d : ℕ)

/- Lemma 37.10.5 (1): in the stated cartesian diagram of thickenings, `f` is flat if and
only if `f'` is flat. -/

/- Lemma 37.10.5 (2): in the stated cartesian diagram of thickenings, `f` is an
isomorphism if and only if `f'` is an isomorphism. -/

/- Lemma 37.10.5 (3): in the stated cartesian diagram of thickenings, `f` is an open
immersion if and only if `f'` is an open immersion. -/

/- Lemma 37.10.5 (4): in the stated cartesian diagram of thickenings, `f` is quasi-compact
if and only if `f'` is quasi-compact. -/

/- Lemma 37.10.5 (5): in the stated cartesian diagram of thickenings, `f` is universally
closed if and only if `f'` is universally closed. -/

/- Lemma 37.10.5 (6): in the stated cartesian diagram of thickenings, `f` is separated if
and only if `f'` is separated. -/

/- Lemma 37.10.5 (7): in the stated cartesian diagram of thickenings, `f` is
quasi-separated if and only if `f'` is quasi-separated. -/

/- Lemma 37.10.5 (8): in the stated cartesian diagram of thickenings, `f` is a
monomorphism if and only if `f'` is a monomorphism. -/

/- Lemma 37.10.5 (9): in the stated cartesian diagram of thickenings, `f` is surjective if
and only if `f'` is surjective. -/

/- Lemma 37.10.5 (10): in the stated cartesian diagram of thickenings, `f` is universally
injective if and only if `f'` is universally injective. -/

/- Lemma 37.10.5 (11): in the stated cartesian diagram of thickenings, `f` is affine if and
only if `f'` is affine. -/

/- Lemma 37.10.5 (12): in the stated cartesian diagram of thickenings, `f` is locally
quasi-finite if and only if `f'` is locally quasi-finite. -/

/- Lemma 37.10.5 (13): in the stated cartesian diagram of thickenings, `f` has relative
dimension `d` if and only if `f'` has relative dimension `d`. -/

/- Lemma 37.10.5 (14): in the stated cartesian diagram of thickenings, `f` is universally
open if and only if `f'` is universally open. -/

/- Lemma 37.10.5 (15): in the stated cartesian diagram of thickenings, `f` is syntomic if
and only if `f'` is syntomic. -/

/- Lemma 37.10.5 (16): in the stated cartesian diagram of thickenings, `f` is smooth if and
only if `f'` is smooth. -/

/- Lemma 37.10.5 (17): in the stated cartesian diagram of thickenings, `f` is unramified if
and only if `f'` is unramified. -/

/- Lemma 37.10.5 (18): in the stated cartesian diagram of thickenings, `f` is étale if and
only if `f'` is étale. -/

/- Lemma 37.10.5 (19): in the stated cartesian diagram of thickenings, `f` is proper if and
only if `f'` is proper. -/

/- Lemma 37.10.5 (20): in the stated cartesian diagram of thickenings, `f` is finite if and
only if `f'` is finite. -/

/- Lemma 37.10.5 (21): in the stated cartesian diagram of thickenings, `f` is finite locally
free if and only if `f'` is finite locally free. -/

/- Lemma 37.10.5 (22): in the stated cartesian diagram of thickenings, `f` is finite locally
free of rank `d` if and only if `f'` is finite locally free of rank `d`. -/

