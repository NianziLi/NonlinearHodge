import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitDimension

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000


open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

variable [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {γ : ℂ → Q.Pts} {t : ℂ}

open FamilyParam

variable (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (ξ : RealTangent j) (C : GeometricChart (fixed F A j.e H e))

/-- Orbifold points specified by a finite holomorphic quotient presentation
of any dimension, independently of the coarse coordinates. -/
def HasOrbitChart (w : Fiber F A j.e H e) : Prop :=
  ∃ (n : ℕ) (O : OrbitChart (fixed F A j.e H e) n), w ∈ range O.w

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] in
theorem orbit_point_covered (x : C.D.Pts)
    (hx : HasOrbitChart (j := j) (C.c x)) : Covered C x := by
  obtain ⟨n,O,hO⟩ := hx
  exact O.covered C (fixed_stable F A j.e H e) hO

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] in
theorem open_orbit_points :
    IsOpen {x : C.D.Pts | HasOrbitChart (j := j) (C.c x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨n,O,hO⟩
  filter_upwards [(saturated_preimage_open O.open_image C.saturated).mem_nhds hO] with y hy
  exact ⟨n,O,hy⟩

/-- Every chart direction, including at a branch value of the orbifold
projection. No dimension or infinitesimal condition on a family is used
in the definition of an orbifold point. -/
theorem orbit_point_hamiltonian (x : C.D.Pts)
    (hx : HasOrbitChart (j := j) (C.c x)) :
    let α := contractedForm pr hc ξ C x (orbit_point_covered C x hx)
    HasFDerivAt (chartPull C (fiberHamiltonian pr hc ξ)) α x.val ∧
    (∀ v d, ((x,v),d) ∈ closure (contractionTriples pr hc ξ C) ↔ d = α v) ∧
    (∀ v d, ((x,v),d) ∈ contractionTriples pr hc ξ C → d = α v) ∧
    (∀ (n : ℕ) (O : OrbitChart (fixed F A j.e H e) n), C.c x ∈ range O.w →
      n = C.D.dim ∧ x ∈ closure {y | FullAt (P := openParam O.U O.op) C O.w y}) ∧
    ∀ (B : GeometricChart (fixed F A j.e H e)) (y : B.D.Pts) (h : C.c x = B.c y),
      α = (contractedForm pr hc ξ B y (orbit_point_covered B y (h ▸ hx))).comp
        (fderiv ℂ (C.transition B) x.val) := by
  obtain ⟨hd,he,ht⟩ := contraction_on_chart pr hc ξ C x (orbit_point_covered C x hx)
  refine ⟨hd,?_,he,?_,fun B y h => ht B y _ h⟩
  · intro v d
    rw [contractedForm_eq]
    exact contraction_graph pr hc ξ C x (orbit_point_covered C x hx) v d
  · intro n O ho
    have hdim : n = C.D.dim := O.dimension_eq C (fixed_stable F A j.e H e) ho
    refine ⟨hdim,?_⟩
    subst n
    exact (orbifold_hamiltonian pr hc ξ C O x ho).2.2.2.1

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
