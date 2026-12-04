/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CoefficientTree
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees0To15

/-!
# Cached Chebyshev coefficient rows for degrees 0 through 15

This module stores the monomial coefficients of the first-kind Chebyshev
polynomials `T_0` through `T_15` in integer lookup trees. The leaves
are ordered by ascending exponent. For each row, a representation theorem
checks the tree splits, identifies its flattened leaves with the corresponding
coefficient list, and verifies that the declared size is the list length.
-/

@[expose] public section

set_option maxRecDepth 8192
set_option linter.style.longLine false

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial.CoefficientCache

/-- The lookup tree of integer coefficients of the degree-0 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row0Part00 : LookupTree ℤ := (.leaf (1))

/-- The degree-0 first-kind Chebyshev coefficient row with declared size 1
and lookup tree `row0Part00`. -/
def row0 : CoefficientRow := ⟨1, row0Part00⟩

/-- The degree-0 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row0_represents : RowRepresents row0 Data.chebyshevRow0 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-1 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row1Part00 : LookupTree ℤ := (.node 1 (.leaf (0)) (.leaf (1)))

/-- The degree-1 first-kind Chebyshev coefficient row with declared size 2
and lookup tree `row1Part00`. -/
def row1 : CoefficientRow := ⟨2, row1Part00⟩

/-- The degree-1 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row1_represents : RowRepresents row1 Data.chebyshevRow1 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-2 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row2Part00 : LookupTree ℤ := (.node 1 (.leaf (-1)) (.node 1 (.leaf (0)) (.leaf (2))))

/-- The degree-2 first-kind Chebyshev coefficient row with declared size 3
and lookup tree `row2Part00`. -/
def row2 : CoefficientRow := ⟨3, row2Part00⟩

/-- The degree-2 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row2_represents : RowRepresents row2 Data.chebyshevRow2 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-3 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row3Part00 : LookupTree ℤ := (.node 2 (.node 1 (.leaf (0)) (.leaf (-3))) (.node 1 (.leaf (0)) (.leaf (4))))

/-- The degree-3 first-kind Chebyshev coefficient row with declared size 4
and lookup tree `row3Part00`. -/
def row3 : CoefficientRow := ⟨4, row3Part00⟩

/-- The degree-3 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row3_represents : RowRepresents row3 Data.chebyshevRow3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-4 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row4Part00 : LookupTree ℤ := (.node 2 (.node 1 (.leaf (1)) (.leaf (0))) (.node 1 (.leaf (-8)) (.node 1 (.leaf (0)) (.leaf (8)))))

/-- The degree-4 first-kind Chebyshev coefficient row with declared size 5
and lookup tree `row4Part00`. -/
def row4 : CoefficientRow := ⟨5, row4Part00⟩

/-- The degree-4 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row4_represents : RowRepresents row4 Data.chebyshevRow4 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-5 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row5Part00 : LookupTree ℤ := (.node 3 (.node 1 (.leaf (0)) (.node 1 (.leaf (5)) (.leaf (0)))) (.node 1 (.leaf (-20)) (.node 1 (.leaf (0)) (.leaf (16)))))

/-- The degree-5 first-kind Chebyshev coefficient row with declared size 6
and lookup tree `row5Part00`. -/
def row5 : CoefficientRow := ⟨6, row5Part00⟩

/-- The degree-5 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row5_represents : RowRepresents row5 Data.chebyshevRow5 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-6 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row6Part00 : LookupTree ℤ := (.node 3 (.node 1 (.leaf (-1)) (.node 1 (.leaf (0)) (.leaf (18)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-48))) (.node 1 (.leaf (0)) (.leaf (32)))))

/-- The degree-6 first-kind Chebyshev coefficient row with declared size 7
and lookup tree `row6Part00`. -/
def row6 : CoefficientRow := ⟨7, row6Part00⟩

/-- The degree-6 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row6_represents : RowRepresents row6 Data.chebyshevRow6 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-7 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row7Part00 : LookupTree ℤ := (.node 4 (.node 2 (.node 1 (.leaf (0)) (.leaf (-7))) (.node 1 (.leaf (0)) (.leaf (56)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-112))) (.node 1 (.leaf (0)) (.leaf (64)))))

/-- The degree-7 first-kind Chebyshev coefficient row with declared size 8
and lookup tree `row7Part00`. -/
def row7 : CoefficientRow := ⟨8, row7Part00⟩

/-- The degree-7 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row7_represents : RowRepresents row7 Data.chebyshevRow7 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-8 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row8Part00 : LookupTree ℤ := (.node 4 (.node 2 (.node 1 (.leaf (1)) (.leaf (0))) (.node 1 (.leaf (-32)) (.leaf (0)))) (.node 2 (.node 1 (.leaf (160)) (.leaf (0))) (.node 1 (.leaf (-256)) (.node 1 (.leaf (0)) (.leaf (128))))))

/-- The degree-8 first-kind Chebyshev coefficient row with declared size 9
and lookup tree `row8Part00`. -/
def row8 : CoefficientRow := ⟨9, row8Part00⟩

/-- The degree-8 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row8_represents : RowRepresents row8 Data.chebyshevRow8 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-9 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row9Part00 : LookupTree ℤ := (.node 5 (.node 2 (.node 1 (.leaf (0)) (.leaf (9))) (.node 1 (.leaf (0)) (.node 1 (.leaf (-120)) (.leaf (0))))) (.node 2 (.node 1 (.leaf (432)) (.leaf (0))) (.node 1 (.leaf (-576)) (.node 1 (.leaf (0)) (.leaf (256))))))

/-- The degree-9 first-kind Chebyshev coefficient row with declared size 10
and lookup tree `row9Part00`. -/
def row9 : CoefficientRow := ⟨10, row9Part00⟩

/-- The degree-9 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row9_represents : RowRepresents row9 Data.chebyshevRow9 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-10 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row10Part00 : LookupTree ℤ := (.node 5 (.node 2 (.node 1 (.leaf (-1)) (.leaf (0))) (.node 1 (.leaf (50)) (.node 1 (.leaf (0)) (.leaf (-400))))) (.node 3 (.node 1 (.leaf (0)) (.node 1 (.leaf (1120)) (.leaf (0)))) (.node 1 (.leaf (-1280)) (.node 1 (.leaf (0)) (.leaf (512))))))

/-- The degree-10 first-kind Chebyshev coefficient row with declared size 11
and lookup tree `row10Part00`. -/
def row10 : CoefficientRow := ⟨11, row10Part00⟩

/-- The degree-10 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row10_represents : RowRepresents row10 Data.chebyshevRow10 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-11 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row11Part00 : LookupTree ℤ := (.node 6 (.node 3 (.node 1 (.leaf (0)) (.node 1 (.leaf (-11)) (.leaf (0)))) (.node 1 (.leaf (220)) (.node 1 (.leaf (0)) (.leaf (-1232))))) (.node 3 (.node 1 (.leaf (0)) (.node 1 (.leaf (2816)) (.leaf (0)))) (.node 1 (.leaf (-2816)) (.node 1 (.leaf (0)) (.leaf (1024))))))

/-- The degree-11 first-kind Chebyshev coefficient row with declared size 12
and lookup tree `row11Part00`. -/
def row11 : CoefficientRow := ⟨12, row11Part00⟩

/-- The degree-11 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row11_represents : RowRepresents row11 Data.chebyshevRow11 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-12 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row12Part00 : LookupTree ℤ := (.node 6 (.node 3 (.node 1 (.leaf (1)) (.node 1 (.leaf (0)) (.leaf (-72)))) (.node 1 (.leaf (0)) (.node 1 (.leaf (840)) (.leaf (0))))) (.node 3 (.node 1 (.leaf (-3584)) (.node 1 (.leaf (0)) (.leaf (6912)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-6144))) (.node 1 (.leaf (0)) (.leaf (2048))))))

/-- The degree-12 first-kind Chebyshev coefficient row with declared size 13
and lookup tree `row12Part00`. -/
def row12 : CoefficientRow := ⟨13, row12Part00⟩

/-- The degree-12 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row12_represents : RowRepresents row12 Data.chebyshevRow12 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-13 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row13Part00 : LookupTree ℤ := (.node 7 (.node 3 (.node 1 (.leaf (0)) (.node 1 (.leaf (13)) (.leaf (0)))) (.node 2 (.node 1 (.leaf (-364)) (.leaf (0))) (.node 1 (.leaf (2912)) (.leaf (0))))) (.node 3 (.node 1 (.leaf (-9984)) (.node 1 (.leaf (0)) (.leaf (16640)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-13312))) (.node 1 (.leaf (0)) (.leaf (4096))))))

/-- The degree-13 first-kind Chebyshev coefficient row with declared size 14
and lookup tree `row13Part00`. -/
def row13 : CoefficientRow := ⟨14, row13Part00⟩

/-- The degree-13 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row13_represents : RowRepresents row13 Data.chebyshevRow13 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-14 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row14Part00 : LookupTree ℤ := (.node 7 (.node 3 (.node 1 (.leaf (-1)) (.node 1 (.leaf (0)) (.leaf (98)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-1568))) (.node 1 (.leaf (0)) (.leaf (9408))))) (.node 4 (.node 2 (.node 1 (.leaf (0)) (.leaf (-26880))) (.node 1 (.leaf (0)) (.leaf (39424)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-28672))) (.node 1 (.leaf (0)) (.leaf (8192))))))

/-- The degree-14 first-kind Chebyshev coefficient row with declared size 15
and lookup tree `row14Part00`. -/
def row14 : CoefficientRow := ⟨15, row14Part00⟩

/-- The degree-14 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row14_represents : RowRepresents row14 Data.chebyshevRow14 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

/-- The lookup tree of integer coefficients of the degree-15 first-kind Chebyshev
polynomial, with leaves in ascending order of powers. -/
def row15Part00 : LookupTree ℤ := (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (0)) (.leaf (-15))) (.node 1 (.leaf (0)) (.leaf (560)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-6048))) (.node 1 (.leaf (0)) (.leaf (28800))))) (.node 4 (.node 2 (.node 1 (.leaf (0)) (.leaf (-70400))) (.node 1 (.leaf (0)) (.leaf (92160)))) (.node 2 (.node 1 (.leaf (0)) (.leaf (-61440))) (.node 1 (.leaf (0)) (.leaf (16384))))))

/-- The degree-15 first-kind Chebyshev coefficient row with declared size 16
and lookup tree `row15Part00`. -/
def row15 : CoefficientRow := ⟨16, row15Part00⟩

/-- The degree-15 coefficient row has a valid tree whose leaves flatten to the
first-kind Chebyshev coefficient list in ascending order of powers, and its declared
size equals the length of that list. -/
theorem row15_represents : RowRepresents row15 Data.chebyshevRow15 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rfl
  · rfl

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial.CoefficientCache
