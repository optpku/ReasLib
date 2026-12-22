/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CoefficientCache.Degrees272To287.Even
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CoefficientCache.Degrees272To287.Odd
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees257To272
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees273To288

/-!
# Representation of Chebyshev coefficient rows for degrees 272 through 287

The even and odd degree trees can be imported separately. Here we verify the
splits and total length of each tree and identify its flattened leaves with
the corresponding list of monomial coefficients in ascending order.
-/

public section

set_option maxRecDepth 8192

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial.CoefficientCache

/-- The degree-272 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row272_represents : RowRepresents row272 Data.chebyshevRow272 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-273 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row273_represents : RowRepresents row273 FirstKind512.row273 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-274 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row274_represents : RowRepresents row274 FirstKind512.row274 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-275 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row275_represents : RowRepresents row275 FirstKind512.row275 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-276 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row276_represents : RowRepresents row276 FirstKind512.row276 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-277 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row277_represents : RowRepresents row277 FirstKind512.row277 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-278 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row278_represents : RowRepresents row278 FirstKind512.row278 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-279 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row279_represents : RowRepresents row279 FirstKind512.row279 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-280 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row280_represents : RowRepresents row280 FirstKind512.row280 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-281 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row281_represents : RowRepresents row281 FirstKind512.row281 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-282 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row282_represents : RowRepresents row282 FirstKind512.row282 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-283 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row283_represents : RowRepresents row283 FirstKind512.row283 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-284 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row284_represents : RowRepresents row284 FirstKind512.row284 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-285 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row285_represents : RowRepresents row285 FirstKind512.row285 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-286 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row286_represents : RowRepresents row286 FirstKind512.row286 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The degree-287 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row287_represents : RowRepresents row287 FirstKind512.row287 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial.CoefficientCache
