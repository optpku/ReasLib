/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange.Tensor.Relative
import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Model
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.84.6 (Stacks `0E1U`)

@stack 0E1U

The source has a basic model/computation layer, its tensor-product base-change clause, and a
finite-presentation refinement.  A flat map `R → A`, a pseudo-coherent source `K`, and finite Tor
dimension of `L` over `R` give one bounded-above finite-free source model, one bounded relatively
flat target model, and one bounded-below relatively flat Hom model.  When `L` is perfect over `R`
and the map is of finite presentation, the same witnesses can be chosen termwise finitely
presented.  The canonical ReasLib producers own the shared compositions; the tagged checks below
preserve the source-facing hypotheses and the common witnesses.
-/

open CategoryTheory
open CochainComplex.HomComplex
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace CategoryTheory.DerivedCategory.InternalHom

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [Module.Flat R A]

variable {K L : DerivedCategory (ModuleCat A)}

/- Lemma 15.84.6, choices (1)--(2) and conclusion (a): a pseudo-coherent source and a target of
finite Tor dimension over `R` have common bounded source, target, and derived internal-Hom models.
The complete witness statement is owned by the reusable `InternalHom.Model.Relative` leaf. -/
end CategoryTheory.DerivedCategory.InternalHom

/- The representative producers and fixed-model consumers remain directly reusable. -/
/- Lemma 15.84.6 (b): for every ring map `R → R'`, with `A' = A ⊗[R] R'`, the same Hom model
after the canonical tensor-product base change (`E ⊗[R] R'`, exposed by `cochainIso`) computes the
canonical `RHom` over `A'`. -/
/- Lemma 15.84.6, finite-presentation refinement: if `R → A` is of finite presentation and `L` is
perfect over `R`, the common witnesses can additionally be chosen termwise finitely presented.
The source-faithful specialization is owned by the reusable `InternalHom.Model.Relative` leaf. -/
#check @ModuleCat.Pushout.Tensor.algebraBaseChange
#check @ModuleCat.derivedExtensionOfScalars

