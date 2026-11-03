/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Bifunctor
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- The underived source action is concrete precomposition, first on DG modules and then on the
homotopy category. -/

/- Lemma 22.31.3 (1) (0BYV): a bimodule morphism acts contravariantly on the actual total
right-derived internal-Hom functors. -/

/- Lemma 22.31.3 (2) (0BYV): if the bimodule morphism is a quasi-isomorphism, the induced
derived natural transformation is an isomorphism. -/

/- A strict bimodule isomorphism gives an explicit companion natural isomorphism. -/

/- The forward map of the derived isomorphism is the derived precomposition transformation. -/

/- The enrichment laws are owned once by total right derivation; the internal-Hom statements
below are its contravariant parameter specialization. -/

/- Before localization, the parameter dependence is an additive and linear functor on the
opposite category of strict bimodules. -/

/- The reusable owner descends this family once to the opposite full derived category of
bimodules. -/

