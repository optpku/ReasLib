/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Chaotic
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AffineRingedComparison

/-!
# Quasi-coherent modules on the associated affine site

An `𝒪`-module on `𝒳_affine` is a module presheaf over the universe-lifted
commutative structure presheaf of the affine inclusion. Cartesianness is
base-change compatibility of sections; quasi-coherence is Mathlib's local
presentation predicate on the chaotic site, on each associated affine
`τ`-site, and after transport along the canonical affine ringed-topos comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Presheaf
open SheafOfModules SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace AffineModule

end AffineModule

namespace AffineModule

end AffineModule

namespace AffineModule

end AffineModule

end AlgebraicGeometry.GroupoidsOver
