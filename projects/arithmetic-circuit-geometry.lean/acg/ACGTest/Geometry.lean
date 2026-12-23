import ACG.Geometry
import ACG.Geometry.CAT0

namespace ACGTest

/-- 三端星形证书对任意伪度量成立；等边三角形（边长 1）代入得 3/2 下界。 -/
example (d : ACG.Geometry.PseudoMetric (Fin 4)) (a b c o : Fin 4) :
    (d.dist a b + d.dist b c + d.dist c a) / 2 ≤ d.dist a o + d.dist b o + d.dist c o :=
  ACG.Geometry.star_three d a b c o

-- 审计入口：`geometry.star.three` 的公理依赖。
#print axioms ACG.Geometry.star_three

#print axioms ACG.Geometry.quadrilateral_of_squared_midpoints
#print axioms ACG.Geometry.FourPorts.no_midpoint_embedding
