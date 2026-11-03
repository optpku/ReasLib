/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedSquare
import StacksCheckRecall

/-!
A smooth (resp. flat) morphism of algebraic stacks restricts to a continuous
and cocontinuous functor of lisse-étale (resp. flat-fppf) sites, inducing a
morphism of ringed topoi that fills a commutative square with the inclusions
of Lemma 103.14.2 and the associated-étale (resp. inherited-fppf) morphism,
and satisfying the mixed identities `f'_*(g')⁻¹ ≅ g⁻¹ f_*` and
`g'_!(f')⁻¹ ≅ f⁻¹ g_!`. The explicit existence hypotheses stand for
the Stacks bounded-site size convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open RingedSite.ToposHom
open scoped Bicategory MorphismOfTopoiIn

universe u

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

variable (f : X ⟶ Y)

section Smooth

/- Lemma 103.15.1 (1): a smooth morphism of algebraic stacks restricts to a
functor X_lisse,étale ⟶ Y_lisse,étale. -/

/- Lemma 103.15.1 (2): the restricted lisse-étale functor is continuous. -/

/- Lemma 103.15.1 (3): the restricted lisse-étale functor is cocontinuous. -/

/- Lemma 103.15.1 (4): the restricted functor gives a morphism of ringed topoi
f' : Sh(X_lisse,étale) ⟶ Sh(Y_lisse,étale). -/

/- Lemma 103.15.1 (5): f' fills a commutative square with the lisse-étale
inclusions g', g and the associated-étale morphism f. -/

/- Lemma 103.15.1 (6): f'_*(g')⁻¹ ≅ g⁻¹ f_* on sheaves of types. -/

/- Lemma 103.15.1 (7): g'_!(f')⁻¹ ≅ f⁻¹ g_! on sheaves of types. -/

end Smooth

section Flat

/- Lemma 103.15.1 (8): a flat morphism of algebraic stacks restricts to a
functor X_flat,fppf ⟶ Y_flat,fppf. -/

/- Lemma 103.15.1 (9): the restricted flat-fppf functor is continuous. -/

/- Lemma 103.15.1 (10): the restricted flat-fppf functor is cocontinuous. -/

/- Lemma 103.15.1 (11): the restricted functor gives a morphism of ringed topoi
f' : Sh(X_flat,fppf) ⟶ Sh(Y_flat,fppf). -/

/- Lemma 103.15.1 (12): f' fills a commutative square with the flat-fppf
inclusions g', g and the inherited-fppf morphism f. -/

/- Lemma 103.15.1 (13): f'_*(g')⁻¹ ≅ g⁻¹ f_* on sheaves of types. -/

/- Lemma 103.15.1 (14): g'_!(f')⁻¹ ≅ f⁻¹ g_! on sheaves of types. -/

end Flat
