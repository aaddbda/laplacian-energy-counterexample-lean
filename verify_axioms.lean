import LaplacianEnergyN2b
import LaplacianEnergyUnbounded
import LaplacianEnergyN20
import SignlessLaplacianEnergyN19

-- v1.0.0: Infinite family G_t (t >= 5, n = 27)
#print axioms RouteC.laplacianEnergy_lt_four_mul_avgDegree
#print axioms RouteC.counterexampleGraph_connected
#print axioms RouteC.counterexampleGraph_indepNumber
#print axioms RouteC.counterexampleGraph_avgDegree_le
#print axioms RouteC.counterexampleGraph_quadForm_ge
#print axioms RouteC.cazenave_n2b_disproved
#print axioms RouteC.cazenave_n2b_counterexample_n27

-- v2.0.0: Unbounded violation family H_{k,t} -> -∞
#print axioms LaplacianEnergyUnbounded.avgDegree
#print axioms LaplacianEnergyUnbounded.laplacianEnergy
#print axioms LaplacianEnergyUnbounded.IsIndepSet
#print axioms LaplacianEnergyUnbounded.indepNumber
#print axioms LaplacianEnergyUnbounded.laplacianEnergy_lt_two_mul_codim_mul_avgDegree
#print axioms LaplacianEnergyUnbounded.isMissingP3Local
#print axioms LaplacianEnergyUnbounded.dec_isMissingP3Local
#print axioms LaplacianEnergyUnbounded.ubAdj
#print axioms LaplacianEnergyUnbounded.dec_ubAdj
#print axioms LaplacianEnergyUnbounded.unboundedGraph
#print axioms LaplacianEnergyUnbounded.decRel_unboundedGraph
#print axioms LaplacianEnergyUnbounded.unboundedGraph_connected
#print axioms LaplacianEnergyUnbounded.unboundedGraph_indepNumber
#print axioms LaplacianEnergyUnbounded.unboundedGraph_avgDegree_le
#print axioms LaplacianEnergyUnbounded.unboundedGraph_quadForm_ge
#print axioms LaplacianEnergyUnbounded.cazenave_n2b_unbounded_linear
#print axioms LaplacianEnergyUnbounded.cazenave_n2b_unbounded

-- v2.0.0: Compressed counterexample at n = 20
#print axioms LaplacianEnergyN20.n20AdjBool
#print axioms LaplacianEnergyN20.n20Graph
#print axioms LaplacianEnergyN20.decRel_n20Graph
#print axioms LaplacianEnergyN20.n20Graph_connected
#print axioms LaplacianEnergyN20.n20Graph_indepNumber
#print axioms LaplacianEnergyN20.n20Graph_avgDegree
#print axioms LaplacianEnergyN20.n20Graph_quadForm_ge
#print axioms LaplacianEnergyN20.cazenave_n2b_disproved_n20

-- v2.0.0: Signless Laplacian energy LE^+ disproof at n = 19
#print axioms SignlessLaplacianEnergyN19.signlessLapMatrix
#print axioms SignlessLaplacianEnergyN19.isHermitian_signlessLapMatrix
#print axioms SignlessLaplacianEnergyN19.signlessLaplacianEnergy
#print axioms SignlessLaplacianEnergyN19.petAdj
#print axioms SignlessLaplacianEnergyN19.pbAdjBool
#print axioms SignlessLaplacianEnergyN19.petersenBarbell
#print axioms SignlessLaplacianEnergyN19.decRel_petersenBarbell
#print axioms SignlessLaplacianEnergyN19.petersenBarbell_connected
#print axioms SignlessLaplacianEnergyN19.petersenBarbell_indepNumber
#print axioms SignlessLaplacianEnergyN19.petersenBarbell_avgDegree
#print axioms SignlessLaplacianEnergyN19.petM2
#print axioms SignlessLaplacianEnergyN19.petersenBarbell_quadForm_le
#print axioms SignlessLaplacianEnergyN19.signless_cazenave_n2b_disproved_n19
