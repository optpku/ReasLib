/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.HomologyZero
import StacksCheckRecall

/-!
# Degree-zero homology of the cotangent complex of a morphism of ring sheaves

Lemma 92.18.6 identifies the cohomology sheaf `H^0(L(φ))` with the sheaf of relative
differentials `Ω(φ)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped SheafOfModules.RingedSite
open scoped SheafOfModules.RingedSite.CotangentComplex

universe u

/- Lemma 92.18.6. Let `C` be a site. Let `A ⟶ B` be a homomorphism of sheaves of rings
on `C`. Then `H^0(L(φ)) = Ω(φ)`. -/

