/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FourierMukai
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Linearity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FourierMukai
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction

/-!
# Fourier–Mukai functors and bounded coherent derived categories

This module re-exports the coherent Fourier–Mukai and derived tensor, pullback,
and pushforward interfaces for integral transforms. It also exports linearity and
comparison for derived categories of coherent modules, together with single-degree
embeddings and restriction of exact functors to bounded derived categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme CategoryTheory.Functor
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FourierMukai

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of k)) (y : Y ⟶ Spec (CommRingCat.of k))
variable [Abelian (RingedSpace.Coh X.toRingedSpace)]
variable [Abelian (RingedSpace.Coh Y.toRingedSpace)]
variable [HasDerivedCategory.{u} (RingedSpace.Coh X.toRingedSpace)]
variable [HasDerivedCategory.{u} (RingedSpace.Coh Y.toRingedSpace)]

variable [IsNoetherian X]
variable [QuasiCompact (Limits.pullback.snd x y)]
variable [QuasiSeparated (Limits.pullback.snd x y)]

end AlgebraicGeometry.Scheme.FourierMukai
