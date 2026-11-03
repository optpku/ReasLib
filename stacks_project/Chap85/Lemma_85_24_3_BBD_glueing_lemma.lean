/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven.Gluing
import StacksCheckRecall

/-!
# BBD gluing for locally given derived modules

A morphism of sites preserving equalizers and pullbacks and a full subcategory
covering its source allow uniformly bounded below local derived modules with
vanishing negative self-Exts to glue uniquely.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite RingedSite.ModuleDerived RingedSite.ModuleDerived.LocallyGiven
open scoped SemiRepresentableFamily

universe ιfam u v w uB vB u' v'

/- Lemma 85.24.3 (BBD glueing lemma)
Under the site, covering, negative self-Ext, and uniform boundedness hypotheses,
a solution exists and is unique up to unique compatible isomorphism. -/

