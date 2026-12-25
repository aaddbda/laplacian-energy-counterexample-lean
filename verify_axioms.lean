import LaplacianEnergyN2b

/-!
Axiom Audit for `LaplacianEnergyN2b`: verifies every exported theorem depends strictly on a subset
of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

#print axioms RouteC.laplacianEnergy_lt_four_mul_avgDegree
#print axioms RouteC.counterexampleGraph_connected
#print axioms RouteC.counterexampleGraph_indepNumber
#print axioms RouteC.counterexampleGraph_avgDegree_le
#print axioms RouteC.counterexampleGraph_quadForm_ge
#print axioms RouteC.cazenave_n2b_disproved
#print axioms RouteC.cazenave_n2b_counterexample_n27
