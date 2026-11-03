/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.UnboundedGluing
import StacksCheckRecall

/-!
# Unbounded BBD gluing for locally given derived modules

Cohomology in a fiberwise weak Serre family and vanishing negative self-Exts
ensure existence and uniqueness of a global solution under the site and
covering hypotheses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.Hom RingedSite.Localization
open RingedSite.ModuleDerived RingedSite.ModuleDerived.LocallyGiven
open scoped SemiRepresentableFamily

universe ιfam wι u v w uB vB u' v'

/- Lemma 85.24.4 (Unbounded BBD glueing lemma)
Under the site, covering, negative self-Ext, and fiberwise Serre cohomology hypotheses,
a solution exists and is unique up to unique compatible isomorphism. -/

