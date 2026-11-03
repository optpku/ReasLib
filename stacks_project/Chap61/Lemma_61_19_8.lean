/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleModuleComparison
import StacksCheckRecall

/-!
# Lemma 61.19.8

Canonical inverse image on module sheaves has weak Serre essential image and
induces an equivalence of bounded-below derived categories, with quasi-inverse
given by restricted right-derived direct image.
-/

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.ObjectProperty Opposite

universe u

variable (X : Scheme.{u}) (Λ : Type (u + 1)) [Ring Λ]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (etaleToProEt X).op.HasLeftKanExtension F]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))]
variable [HasDerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))]

/- Lemma 61.19.8. Inverse image induces an equivalence onto the bounded-below
complexes whose cohomology lies in its weak Serre essential image. The
quasi-inverse is the restriction of the canonical right-derived direct image. -/

