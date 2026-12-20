/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Notation

/-!
# Chebyshev coefficients for degrees 16 through 31

The integer lists in this module give the monomial coefficients of the
first-kind Chebyshev polynomials `T_16` through `T_31`, in ascending
order of powers. Each list includes the zero coefficients for powers of the
opposite parity, so the position of each entry is its exponent.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Data

/-- Integer coefficients of the degree-16 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow16 : List ℤ :=
  [1, 0, (-128), 0, 2688, 0, (-21504), 0, 84480, 0, (-180224), 0, 212992, 0, (-131072), 0,
    32768]

/-- Integer coefficients of the degree-17 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow17 : List ℤ :=
  [0, 17, 0, (-816), 0, 11424, 0, (-71808), 0, 239360, 0, (-452608), 0, 487424, 0, (-278528),
    0, 65536]

/-- Integer coefficients of the degree-18 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow18 : List ℤ :=
  [(-1), 0, 162, 0, (-4320), 0, 44352, 0, (-228096), 0, 658944, 0, (-1118208), 0, 1105920, 0,
    (-589824), 0, 131072]

/-- Integer coefficients of the degree-19 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow19 : List ℤ :=
  [0, (-19), 0, 1140, 0, (-20064), 0, 160512, 0, (-695552), 0, 1770496, 0, (-2723840), 0,
    2490368, 0, (-1245184), 0, 262144]

/-- Integer coefficients of the degree-20 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow20 : List ℤ :=
  [1, 0, (-200), 0, 6600, 0, (-84480), 0, 549120, 0, (-2050048), 0, 4659200, 0, (-6553600), 0,
    5570560, 0, (-2621440), 0, 524288]

/-- Integer coefficients of the degree-21 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow21 : List ℤ :=
  [0, 21, 0, (-1540), 0, 33264, 0, (-329472), 0, 1793792, 0, (-5870592), 0, 12042240, 0,
    (-15597568), 0, 12386304, 0, (-5505024), 0, 1048576]

/-- Integer coefficients of the degree-22 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow22 : List ℤ :=
  [(-1), 0, 242, 0, (-9680), 0, 151008, 0, (-1208064), 0, 5637632, 0, (-16400384), 0, 30638080,
    0, (-36765696), 0, 27394048, 0, (-11534336), 0, 2097152]

/-- Integer coefficients of the degree-23 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow23 : List ℤ :=
  [0, (-23), 0, 2024, 0, (-52624), 0, 631488, 0, (-4209920), 0, 17145856, 0, (-44843008), 0,
    76873728, 0, (-85917696), 0, 60293120, 0, (-24117248), 0, 4194304]

/-- Integer coefficients of the degree-24 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow24 : List ℤ :=
  [1, 0, (-288), 0, 13728, 0, (-256256), 0, 2471040, 0, (-14057472), 0, 50692096, 0,
    (-120324096), 0, 190513152, 0, (-199229440), 0, 132120576, 0, (-50331648), 0, 8388608]

/-- Integer coefficients of the degree-25 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow25 : List ℤ :=
  [0, 25, 0, (-2600), 0, 80080, 0, (-1144000), 0, 9152000, 0, (-45260800), 0, 146227200, 0,
    (-317521920), 0, 466944000, 0, (-458752000), 0, 288358400, 0, (-104857600), 0, 16777216]

/-- Integer coefficients of the degree-26 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow26 : List ℤ :=
  [(-1), 0, 338, 0, (-18928), 0, 416416, 0, (-4759040), 0, 32361472, 0, (-141213696), 0,
    412778496, 0, (-825556992), 0, 1133117440, 0, (-1049624576), 0, 627048448, 0, (-218103808),
    0, 33554432]

/-- Integer coefficients of the degree-27 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow27 : List ℤ :=
  [0, (-27), 0, 3276, 0, (-117936), 0, 1976832, 0, (-18670080), 0, 109983744, 0, (-428654592),
    0, 1143078912, 0, (-2118057984), 0, 2724986880, 0, (-2387607552), 0, 1358954496, 0,
    (-452984832), 0, 67108864]

/-- Integer coefficients of the degree-28 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow28 : List ℤ :=
  [1, 0, (-392), 0, 25480, 0, (-652288), 0, 8712704, 0, (-69701632), 0, 361181184, 0,
    (-1270087680), 0, 3111714816, 0, (-5369233408), 0, 6499598336, 0, (-5402263552), 0,
    2936012800, 0, (-939524096), 0, 134217728]

/-- Integer coefficients of the degree-29 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow29 : List ℤ :=
  [0, 29, 0, (-4060), 0, 168896, 0, (-3281408), 0, 36095488, 0, (-249387008), 0, 1151016960, 0,
    (-3683254272), 0, 8341487616, 0, (-13463453696), 0, 15386804224, 0, (-12163481600), 0,
    6325010432, 0, (-1946157056), 0, 268435456]

/-- Integer coefficients of the degree-30 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow30 : List ℤ :=
  [(-1), 0, 450, 0, (-33600), 0, 990080, 0, (-15275520), 0, 141892608, 0, (-859955200), 0,
    3572121600, 0, (-10478223360), 0, 22052208640, 0, (-33426505728), 0, 36175872000, 0,
    (-27262976000), 0, 13589544960, 0, (-4026531840), 0, 536870912]

/-- Integer coefficients of the degree-31 first-kind Chebyshev polynomial,
in ascending order of powers. -/
def chebyshevRow31 : List ℤ :=
  [0, (-31), 0, 4960, 0, (-236096), 0, 5261568, 0, (-66646528), 0, 533172224, 0, (-2870927360),
    0, 10827497472, 0, (-29297934336), 0, 57567870976, 0, (-82239815680), 0, 84515225600, 0,
    (-60850962432), 0, 29125246976, 0, (-8321499136), 0, 1073741824]

end ADMM.UnitCircle.LowerCertificate.Data
