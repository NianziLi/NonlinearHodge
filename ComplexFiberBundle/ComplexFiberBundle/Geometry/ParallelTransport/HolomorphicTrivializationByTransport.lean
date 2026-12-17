import ComplexFiberBundle.Geometry.ParallelTransport.RadialProductCharts

/-! # Radial holomorphic products for a complete holomorphic connection

Li–Sheng, arXiv:2602.13838v3, §3.2, Lemma 3.16, source line 1338,
`lem:hol_triv_via_conn` and `eq:ODE_with_parameters`.

Use the smooth splitting of Definition 3.10 on a holomorphic submersion
in adapted product charts with holomorphic inverses. Holomorphicity is
complex differentiability of the splitting matrix in these charts. The
projection block is the identity by `matrix_graph`, so this is exactly
holomorphicity of the vertical coefficients. Completeness only quantifies
over individual horizontal lifts. Existence of a coordinate product over
an entire base neighborhood, or flatness, is never an input.

Adjoin the constant slope in the fixed base chart as an extra variable.
In each moving total chart, transform this velocity by the differential
of the base coordinate change and apply the lift matrix. The resulting
autonomous system is holomorphic. The parametric Picard flow gives a
germ holomorphic in the initial data, and real ODE comparison identifies
this germ with every horizontal trajectory through it. Two-sided local
continuation propagates holomorphic dependence through the closed
interval. Reversing the segment proves both inverse identities. Applying
the same dependence theorem to the reversed segments yields joint
holomorphicity of the other map as well.

This supplies the local holomorphic products used in the parent
Theorem 3.21. Homotopy invariance under flatness and the monodromy
comparison remain separate steps. Theorems 1.16 and 6.32 additionally
require the geometry of arbitrary curve families, the moduli spaces
and the nonabelian Hodge comparison. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

open NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas (Fiber)
open CoverDolbeault SplittingCochains
open NzLean.HolomorphicConnections.RealBundleTransport
variable {X S E B V ι : Type u}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  {f : X → S} {U : OpenCover X ι}
  (P : AdaptedFibration E B V f U)
  (A : SmoothConnection (E := E) (B := B) (f := f) P.atlas.smoothHomForms)

/-- Lemma 3.16 in the adapted-atlas formulation of Definition 3.10.
The coordinate ball is open and contains the chosen center. The actual
sliced fiber is used with its induced complex manifold structure. The
trivialization of the entire inverse image and its inverse are both
holomorphic. The inverse on each slice is the prescribed radial transport. -/
theorem holomorphicTrivializationByTransport (surj : Function.Surjective f)
    (H : Holomorphic P A) (complete : Complete P A) (o : S) :
    letI := P.atlas.fiberChartedSpace o
    IsManifold 𝓘(ℂ,V) ∞ (Fiber f o) ∧
      ∃ C : Patch B o, o ∈ C.domain ∧ IsOpen C.domain ∧
        ∃ e : Bundle.Trivialization (Fiber f o) f,
          e.baseSet = C.domain ∧ e.source = f ⁻¹' C.domain ∧
          e.target = C.domain ×ˢ univ ∧
          e.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) ∧
          ∀ (b : S) (hb : b ∈ C.domain) (z : Fiber f o),
            e.toOpenPartialHomeomorph.symm (b,z) =
              (parallelTransportAlong P A (C.path C.center hb) (complete _)
                ⟨z.val,z.property.trans (C.arc_zero C.center b).symm⟩).val := by
  let := P.atlas.fiberChartedSpace o
  obtain ⟨y,hy⟩ := surj o
  let a : Fiber f o := ⟨y,hy⟩
  obtain ⟨C⟩ := hasPatch B o
  obtain ⟨T⟩ := travelExists P A C complete
  refine ⟨P.atlas.fiber_isManifold_of_inverseHolomorphic o H.inv,C,C.center,
    C.isOpen,T.productChart H a,rfl,rfl,rfl,T.productHolomorphic H a,?_⟩
  intro b hb z
  exact T.productEndpoint H a b hb z (complete _ _)

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
