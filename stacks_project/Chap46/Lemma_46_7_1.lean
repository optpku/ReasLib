/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.Adequate
public import ReasLib.CategoryTheory.DerivedCategory.SerreQuotient.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.SerreQuotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty Opposite
open AlgebraicGeometry
open SerreClassLocalization.Derived ExactFunctor.Derived
open Equivalence.MapDerivedCategory

noncomputable section

universe u

variable (S : Scheme.{u}) (τ : StandardTopology)

/- Lemma 46.7.1 (1): the unbounded derived category of adequate modules, localized at
complexes with parasitic cohomology, is the derived category of quasicoherent modules. -/

/- Lemma 46.7.1 (2): the bounded-below derived category of adequate modules, localized at
complexes with parasitic cohomology, is the bounded-below derived category of quasicoherent
modules. -/

/- Lemma 46.7.1 (3): the bounded-above derived category of adequate modules, localized at
complexes with parasitic cohomology, is the bounded-above derived category of quasicoherent
modules. -/

/- Lemma 46.7.1 (4): the bounded derived category of adequate modules, localized at
complexes with parasitic cohomology, is the bounded derived category of quasicoherent modules. -/

