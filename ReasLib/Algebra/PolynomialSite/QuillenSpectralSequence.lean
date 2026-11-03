/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.Algebra.PolynomialSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quillen spectral sequence

For a surjective ring map `A → B`, the sheaf `omegaSheaf A B` of `underline{B}`-modules
on `PolynomialSite A B` yields a cohomological spectral sequence with
`E₁^{p, q} = H_{-p-q}(PolynomialSite A B, Sym^p (omegaSheaf A B))` abutting to
`Tor^A_{-p-q}(B, B)`, together with vanishing of `H_i` of `Sym^k` for `i < k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Algebra
open CommAlgCat.Over.Polynomial.Site
open CategoryTheory.CategoryHomology
open FilteredComplex.Cohomology.Convergence
open scoped DerivedTensorChangeOfRings DerivedTensorWithAlgebra

noncomputable section

universe u

namespace Algebra.CotangentComplex.QuillenSpectralSequence

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ (ModuleCat.{u} B)]
variable [HasProjectiveResolutions ((PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B)]

namespace ConvergesTo

end ConvergesTo

namespace IsQuillen

end IsQuillen

end Algebra.CotangentComplex.QuillenSpectralSequence
