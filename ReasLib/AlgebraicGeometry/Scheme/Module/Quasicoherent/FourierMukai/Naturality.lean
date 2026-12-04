/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Naturality imports for Fourier–Mukai functors

This module re-exports the Fourier–Mukai setup for quasi-coherent modules,
monoidal category theory, and the restriction of natural transformations and
natural isomorphisms to full subcategories. The restriction applies when
both functors preserve the chosen object properties.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
