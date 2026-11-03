/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.AddCommGrp.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UpperShriek.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pointed
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Shriek.PointedComparison
public import ReasLib.CategoryTheory.Sites.Point.PointedForgetful
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Remark 63.6.6: a locally quasi-finite morphism induces a left adjoint on pointed étale sheaves. -/

/- Remark 63.6.6: the stalk of pointed lower shriek is a coproduct over the geometric fibre. -/

/- Remark 63.6.6: the upper shriek of a pointed skyscraper is a product over the geometric fibre. -/

/- Remark 63.6.6: forgetting abelian coefficients gives the lower shriek comparison. -/

/- Remark 63.6.6: the lower comparison is compatible with coherent stalk descriptions. -/

/- Remark 63.6.6: forgetting abelian coefficients gives the upper shriek mate comparison. -/

/- Remark 63.6.6: the upper comparison is compatible with fibrewise skyscraper products. -/

/- Remark 63.6.6: the upper forgetful comparison is an isomorphism. -/

end
