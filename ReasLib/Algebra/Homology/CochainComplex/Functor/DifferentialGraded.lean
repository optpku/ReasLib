/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy

/-!
# Additive Functors as DG Functors of Cochain Complexes

An additive functor acts degreewise on the Hom complexes of cochain complexes.
This file packages that action as a differential graded functor and records
the concrete computation rules inherited by its closed and homotopy-category
companions.
-/

@[expose] public section

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

noncomputable section

universe u u' v v'

namespace CategoryTheory

variable {𝒝 : Type u} {𝒝' : Type u'}
variable [Category.{v} 𝒝] [Category.{v'} 𝒝']
variable [Preadditive 𝒝] [Preadditive 𝒝']
variable (F : 𝒝 ⥤ 𝒝') [F.Additive]

namespace Functor

namespace mapCochainDg

namespace mapComp

end mapComp

namespace mapK

end mapK

end mapCochainDg

end Functor

end CategoryTheory
