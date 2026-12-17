import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCTWFields
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartanAdjoint
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient

noncomputable section
open Complex Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Set Dirichlet Dirichlet.Parametric
open ProductVariation


open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open OrbitDefect OrbitDefect.ProductChart
open DeRhamCharts DeRhamCharts.DifferentialModuli.Comparison
open NzLean.VariationNonabelianHodgeStructure NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {X ι U : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

def compactDagger (ss : SemisimpleGroup G) (s : Isom.Cartan L K) :
    Coord d →ₛₗ[starRingEnd ℂ] Coord d where
  toFun := s.adjoint
  map_add' := (s.adjoint_laws ss).2.1
  map_smul' := (s.adjoint_laws ss).2.2

private theorem compactDagger_smooth (ss : SemisimpleGroup G) (s : Isom.Cartan L K) :
    ContDiff ℝ ∞ s.adjoint := by
  let T : Coord d →ₗ[ℝ] Coord d := {
    toFun := s.adjoint
    map_add' := (s.adjoint_laws ss).2.1
    map_smul' := by
      intro a v
      change s.adjoint (a • v) = a • s.adjoint v
      rw [← Complex.coe_smul,(s.adjoint_laws ss).2.2,Complex.conj_ofReal,Complex.coe_smul] }
  exact T.toContinuousLinearMap.contDiff

/-- Conjugate the compact adjoint by the frame multiplier taking the
fixed section to the reduction. The minus sign of compact conjugation
is already included in the definition of the adjoint. -/
def cartanFrame (ss : SemisimpleGroup G) (s : Isom.Cartan L K) (g : G) :
    Coord d →ₛₗ[starRingEnd ℂ] Coord d :=
  (adjointAt (LieCharts.ofComplex e L).dolbeaultCharts 1 g).toLinearMap.comp
    ((compactDagger ss s).comp
      (adjointAt (LieCharts.ofComplex e L).dolbeaultCharts 1 g⁻¹).toLinearMap)

theorem cartanFrame_smooth (ss : SemisimpleGroup G) (s : Isom.Cartan L K)
    {g : U → G} {p : U} (h : Into ((LieCharts.ofComplex e L).dolbeaultCharts) g p) (v : Coord d) :
    ContDiffAt ℝ ∞ (fun x => cartanFrame ss s (g x) v) p := by
  let H := (LieCharts.ofComplex e L).dolbeaultCharts
  have hg : ComplexSemisimple H 1 := (LieCharts.ofComplex e L).complexSemisimple ss
  have smooth (f : U → G) (hf : Into H f p) :
      ContDiffAt ℝ ∞ (fun x => adjointAt H 1 (f x)) p := by
    obtain ⟨i,hi⟩ := H.cover (f p)
    have hd : ContDiffAt ℂ ∞ (fun z => adjointAt H 1 ((H.c i).symm z)) (H.c i (f p)) :=
      (differentiableOn_contDiffOn_complex (H.c i).open_target
        (f:=fun z => adjointAt H 1 ((H.c i).symm z))
        (fun z hz => (hg.adjoint_hol i z hz).differentiableWithinAt)).contDiffAt
        ((H.c i).open_target.mem_nhds ((H.c i).map_source hi))
    apply ((hd.restrict_scalars ℝ).comp p (hf.2 i hi)).congr_of_eventuallyEq
    filter_upwards [hf.1.eventually ((H.c i).open_source.eventually_mem hi)] with x hx
    simp only [Function.comp_apply,(H.c i).left_inv hx]
  let A := ContinuousLinearMap.restrictScalarsL ℂ (Coord d) (Coord d) ℝ ℝ
  have ha := A.contDiff.contDiffAt.comp p (smooth _ (Into.inv hg h))
  have hb := A.contDiff.contDiffAt.comp p (smooth _ h)
  exact hb.clm_apply ((compactDagger_smooth ss s).contDiffAt.comp p
    (ha.clm_apply (contDiffAt_const (c:=v))))

/-- The reduction can be read by unrelated local multipliers near
each point. No global choice of a smooth compact frame is required. -/
theorem marked_dagger_regular (ss : SemisimpleGroup G) (s : Isom.Cartan L K)
    (m : SliceMotion j U)
    (τ : U → ι → ℂ → Coord d →ₛₗ[starRingEnd ℂ] Coord d)
    (hτ : ∀ i z, z ∈ (j.e i).target → ∃ g : U × ℂ → G, Into ((LieCharts.ofComplex e L).dolbeaultCharts) g (0,z) ∧
      ∀ᶠ p in 𝓝 ((0:U),z), ∀ v, τ p.1 i p.2 v =
        adjointAt ((LieCharts.ofComplex e L).dolbeaultCharts) 1 (g p)
          (s.adjoint (adjointAt ((LieCharts.ofComplex e L).dolbeaultCharts) 1 (g p)⁻¹ v))) :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    letI := hg.chartRing
    letI := hg.chartAlgebra
    RegularAdjoint j 0 (ctwAdjoint (L:=Coord (LieCharts.ofComplex e L).dim) m τ) := by
  let hg₀ := (LieCharts.ofComplex e L).complexSemisimple ss
  let _ := hg₀.chartRing
  let _ := hg₀.chartAlgebra
  apply ctwAdjoint_regular (L:=Coord (LieCharts.ofComplex e L).dim)
  intro v i z hz l
  obtain ⟨g,hg,he⟩ := hτ i z hz
  have hl : ContDiff ℝ 2 l := l.toContinuousLinearMap.contDiff.restrict_scalars ℝ
  apply (hl.contDiffAt.comp (0,z) ((cartanFrame_smooth ss s hg v).of_le
    (by simp))).congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact congrArg l (hp v)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
