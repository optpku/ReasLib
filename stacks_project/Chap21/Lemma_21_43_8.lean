/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.SmallSources
import StacksCheckRecall

@[expose] public section

/- Lemma 21.43.8 (0GYZ): one cardinal simultaneously bounds nonzero sources for all nonzero
objects of the canonical `ModulesOnCategory.Chaotic.QC` subcategory and the componentwise
factorizations of maps from bounded objects into countable coproducts. -/

/- The reusable API separates the size function, bounded object set, two source clauses, and
the bridge to the abstract Brown-representability criterion. -/
#check @SheafOfModules.CochainComplex.derivedObjectCardinal

/- The cardinal and small Brown set are specified data, independent of the deferred
proofs of their detecting and factorization properties. -/
#check @CategoryTheory.ModulesOnCategory.Chaotic.sizeBound

