/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.ModulePushforwardSpectralSequence
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Limits FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

universe u

/- Lemma 96.19.12: A faithful morphism whose essential image covers locally and
whose source has equalizers yields the relative Čech-to-pushforward spectral
sequence of module sheaves for every standard topology. -/

