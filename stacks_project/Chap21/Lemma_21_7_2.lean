/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cohomology.SectionsComparison
public import ReasLib.CategoryTheory.Sites.Cohomology.Derived
public import StacksCheckRecall

/-!
Lemma 21.7.2 (03YU) is a recall entry.  Under the hypotheses of Sites, Lemma 7.21.8, a functor
`u : C ⥤ D` is continuous and cocontinuous, preserves the relevant fibre products, and is fully
faithful with the terminal-object compatibility from that lemma.  The reusable data owners are
the underived and total-derived `NatIso`s in
`CategoryTheory.SiteAbelianSectionsDerived`. The `HPrime.functorIso` owner additionally records
the preservation of injectives used by the source proof, rather than hiding that condition in an
objectwise existence statement.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace CategoryTheory.SiteAbelianSectionsDerived

/- The source item has one theorem, so the checks deliberately keep the source label on the
   block rather than inventing clause numbers. -/
@[stacks 03YU "underived sections comparison"]
#check @sectionsIso

@[stacks 03YU "terminal-compatible global sections comparison"]
#check @globalSectionsIso

end CategoryTheory.SiteAbelianSectionsDerived

namespace CategoryTheory.Sheaf

/- The standard global-cohomology projection remains a separate ReasLib owner. -/

end CategoryTheory.Sheaf
