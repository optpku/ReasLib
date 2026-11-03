/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v w z t

open CategoryTheory
open scoped DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v} [DifferentialGradedCategory.{u, v, w} R C]
variable {E : Type z} [Category.{t} E]
variable (x : C) 

/- Lemma 22.32.1 (09LK): if ordinary `RHom(x, -)` is source-defined everywhere after
forgetting the `endomorphismDGA x`-action, the canonical enriched right-derived functor takes
values in derived right modules over `endomorphismDGA x`. -/

/- The source hypothesis is the everywhere-definedness of the ordinary underlying derived-Hom
functor. -/

/- Forgetting the endomorphism action promotes that hypothesis to enriched definedness without
any local instance installation. -/

/- Under the standard triangulated localization hypotheses, the canonical total right-derived
functor is exact. -/

/- After deriving, forgetting the endomorphism action recovers the usual right-derived
representable functor by the canonical uniqueness isomorphism. -/

