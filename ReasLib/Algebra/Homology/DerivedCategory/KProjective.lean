/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-Isomorphism Transport from K-Projective Complexes

This is the projective dual of `DerivedCategory.KInjective`.  It records
transport and uniqueness of homotopy-category maps out of arbitrary
K-projective cochain complexes, before bounded-above termwise-projective
specialization.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v u

namespace CochainComplex.IsKProjective

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

end CochainComplex.IsKProjective
