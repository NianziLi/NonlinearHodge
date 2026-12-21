import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedSurface

/-!
# Connectedness of the twisted ruled surfaces

The twist changes the complex structure on a fixed topological product.
The complex torus is a quotient of a connected space, and the sphere
is the one-point compactification of a noncompact connected space.
-/

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Examples DegreeChange

theorem connected (u : ℂ) : ConnectedSpace (Twisted u) := by
  let _ : ConnectedSpace Square.Torus :=
    Square.covering.surjective.connectedSpace Square.covering.continuous
  exact (product u).connectedSpace_iff.mpr inferInstance

theorem preconnected (u : ℂ) : PreconnectedSpace (Twisted u) :=
  (connected u).toPreconnectedSpace

end NonlinearBKNMorphism.Polarized.Jumping.Twisted
