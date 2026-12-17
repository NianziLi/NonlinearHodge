import ComplexFiberBundle.Geometry.HodgeVariation.TranslatedFrameAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open BundleTypes

variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open FramedJet
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

variable (h : FrameAtlas.Compatible A (U.chartFamily pr))
    [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)


omit [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
theorem section_overlap (i k : κ) (x : S) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) :
    U.sectionAt k x = A.R (U.ratio pr i (U.sectionAt k x)) (U.sectionAt i x) := by
  have hπ := U.projects k x hk
  have hu := U.recover pr i (U.sectionAt k x) (by rwa [hπ])
  rw [hπ] at hu
  exact hu.symm

omit [FiniteDimensional ℂ Z] in
include hc in
theorem recenter (i k : κ) (x : S) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) :
    let A' := U.frameAtlas pr h
    let g := U.ratio pr i (U.sectionAt k x)
    ((A'.c (A'.tr (k,e,1) g⁻¹)).symm (axis H e (j.e k x))) ∈ (A'.c (i,e,1)).source := by
  intro A' g
  change A.R ((H.c e).symm (H.c e 1) * (1 * g⁻¹)) (U.sectionAt k x) ∈ _
  rw [(H.c e).left_inv hc.identityChart,one_mul,one_mul,U.section_overlap pr i k x hi hk,pr.act]
  change A.R (g * g⁻¹) _ ∈ _
  rw [mul_inv_cancel]
  exact U.unit_mem pr h hi hc.identityChart

omit [FiniteDimensional ℂ Z] in
theorem recenter_germ (i k : κ) (x : S) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) (g : G) :
    ∀ᶠ y in 𝓝 (axis H e (j.e k x)),
      let z := j.e i ((j.e k).symm y.1)
      let q := U.ratio pr i (U.sectionAt k ((j.e i).symm z))
      switchChart (U.frameAtlas pr h) (i,e,1) (k,e,1) g y =
        (z,H.c e (q * (H.c e).symm y.2 * g⁻¹)) := by
  let p := axis H e (j.e k x)
  have q : p.1 ∈ (j.e k).target := (j.e k).map_source hk
  have hm : (j.e k).symm p.1 ∈ (j.e i).source := by
    change (j.e k).symm (j.e k x) ∈ _
    rwa [(j.e k).left_inv hk]
  have hl : ContinuousAt (fun y : ℂ × Z => (j.e k).symm y.1) p :=
    ((j.e k).symm.continuousAt q).comp (f := Prod.fst) (x := p) continuousAt_fst
  have hf : ContinuousAt (Prod.fst : ℂ × Z → ℂ) p := continuousAt_fst
  filter_upwards [hf.eventually ((j.e k).open_target.eventually_mem q),
    hl.eventually ((j.e i).open_source.eventually_mem hm)] with y hy hy'
  let s := (j.e k).symm y.1
  change (U.frameAtlas pr h).c (i,e,1)
    (A.R ((H.c e).symm y.2 * (1 * g⁻¹)) (U.σ k y.1)) =
    (j.e i s,H.c e (U.ratio pr i (U.sectionAt k ((j.e i).symm (j.e i s))) *
      (H.c e).symm y.2 * g⁻¹))
  rw [one_mul,← U.section_value hy,U.section_overlap pr i k s hy' ((j.e k).map_target hy),
    pr.act,U.unit_apply pr h hy',(j.e i).left_inv hy',mul_assoc]

def jetCoordinates (hc : ComplexSemisimple H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    Coordinates (U.frameAtlas pr h) H e (U.asJet pr hc) := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨fun i => (i,e,1),LinearEquiv.refl ℂ Z,fun _ _ => rfl,
    fun _ _ hz => ⟨hz,(H.c e).map_source hc.identityChart⟩,?_⟩
  intro i k x hi hk
  let f := fun z => U.ratio pr i (U.sectionAt k ((j.e i).symm z))
  let g := U.ratio pr i (U.sectionAt k x)
  have he : f (j.e i x) = g := by simp only [f,g,(j.e i).left_inv hi]
  have hd := (U.ratio_hol pr i k x hi hk).mul (GroupAt.const H g⁻¹ _) hc
  have hd' : DifferentiableAt ℂ (fun z => H.c e (f z * g⁻¹)) (j.e i x) := by
    apply hd.2 e
    change f (j.e i x) * g⁻¹ ∈ _
    rw [he,mul_inv_cancel]
    exact hc.identityChart
  refine ⟨f,?_⟩
  dsimp only
  rw [he]
  exact ⟨U.recenter pr h hc i k x hi hk,fun _ => rfl,hd'.hasDerivAt,
    U.recenter_germ pr h (e := e) i k x hi hk g⟩

theorem jet_unit :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    (U.jetCoordinates pr h hc).UnitFrames := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro i z hz
  filter_upwards [(H.c e).open_target.eventually_mem ((H.c e).map_source hc.identityChart)]
    with y hy
  change (U.frameAtlas pr h).c (i,e,1)
    (A.R ((H.c e).symm y) (((U.frameAtlas pr h).c (i,e,1)).symm (z,H.c e 1))) = (z,y)
  rw [U.unit_inverse pr h]
  dsimp only
  rw [(H.c e).left_inv hc.identityChart,pr.unit,← U.section_value hz,
    U.unit_apply pr h ((j.e i).map_target hz),(j.e i).right_inv hz,(H.c e).right_inv hy]

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
