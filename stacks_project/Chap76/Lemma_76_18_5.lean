/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Thickening.Deformation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsThickening

variable {S : Scheme.{u}} {X X' Y Y' B B' : AlgebraicSpace S}
variable {iX : X ⟶ X'} {iY : Y ⟶ Y'} {iB : B ⟶ B'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}
variable {pX : X ⟶ B} {pX' : X' ⟶ B'} {pY : Y ⟶ B} {pY' : Y' ⟶ B'}

variable  [finiteTypeY' : LocallyOfFiniteType pY']
variable [flatX' : Flat pX'] [finitePresentationX' : LocallyOfFinitePresentation pX']
variable (sq : CommSq f iX iY f')
variable (triangle : f ≫ pY = pX) (triangle' : f' ≫ pY' = pX')
variable (pullbackX : IsPullback pX iX iB pX') (pullbackY : IsPullback pY iY iB pY')
variable (d : ℕ)

/- Lemma 76.18.5 (1): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is representable if and only if `f'` is representable. -/

/- Lemma 76.18.5 (2): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is flat if and only if `f'` is flat. -/

/- Lemma 76.18.5 (3): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is an isomorphism if and only if `f'` is an isomorphism. -/

/- Lemma 76.18.5 (4): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is an open immersion if and only if `f'` is an open immersion. -/

/- Lemma 76.18.5 (5): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is quasi-compact if and only if `f'` is quasi-compact. -/

/- Lemma 76.18.5 (6): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is universally closed if and only if `f'` is universally closed. -/

/- Lemma 76.18.5 (7): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is separated if and only if `f'` is separated. -/

/- Lemma 76.18.5 (8): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is quasi-separated if and only if `f'` is quasi-separated. -/

/- Lemma 76.18.5 (9): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is a monomorphism if and only if `f'` is a monomorphism. -/

/- Lemma 76.18.5 (10): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is surjective if and only if `f'` is surjective. -/

/- Lemma 76.18.5 (11): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is universally injective if and only if `f'` is universally injective. -/

/- Lemma 76.18.5 (12): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is affine if and only if `f'` is affine. -/

/- Lemma 76.18.5 (13): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is locally quasi-finite if and only if `f'` is locally quasi-finite. -/

/- Lemma 76.18.5 (14): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is locally of finite type of relative dimension `d` if and only if
`f'` is locally of finite type of relative dimension `d`. -/

/- Lemma 76.18.5 (15): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is universally open if and only if `f'` is universally open. -/

/- Lemma 76.18.5 (16): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is syntomic if and only if `f'` is syntomic. -/

/- Lemma 76.18.5 (17): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is smooth if and only if `f'` is smooth. -/

/- Lemma 76.18.5 (18): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is unramified if and only if `f'` is unramified. -/

/- Lemma 76.18.5 (19): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is étale if and only if `f'` is étale. -/

/- Lemma 76.18.5 (20): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is proper if and only if `f'` is proper. -/

/- Lemma 76.18.5 (21): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is finite if and only if `f'` is finite. -/

/- Lemma 76.18.5 (22): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is finite locally free if and only if `f'` is finite locally free. -/

/- Lemma 76.18.5 (23): in the stated cartesian diagram of thickenings of algebraic
spaces, `f` is finite locally free of rank `d` if and only if `f'` is finite
locally free of rank `d`. -/

end AlgebraicGeometry.AlgebraicSpace.IsThickening
