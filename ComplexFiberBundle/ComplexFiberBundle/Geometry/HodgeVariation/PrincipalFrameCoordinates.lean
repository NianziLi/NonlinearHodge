import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalFrameFunctions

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


omit [Group G] [IsTopologicalGroup G] in
theorem section_value {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target) :
    U.sectionAt i ((j.e i).symm z) = U.σ i z := by
  rw [sectionAt,(j.e i).right_inv hz]

omit [IsTopologicalGroup G] in
theorem framePoint_project {i : κ} {k : η} {g : G} {y : ℂ × Z}
    (hy : y.1 ∈ (j.e i).target) :
    A.π (U.framePoint i k g y) = (j.e i).symm y.1 :=
  ((A.fibers (U.σ i y.1) (U.framePoint i k g y)).mpr ⟨_,rfl⟩).symm.trans
    (U.frame i _ hy).1.2.1

omit [IsTopologicalGroup G] in
theorem framePoint_ratio {i : κ} {k : η} {g : G} {y : ℂ × Z}
    (hy : y.1 ∈ (j.e i).target) :
    U.ratio pr i (U.framePoint i k g y) = (H.c k).symm y.2 * g := by
  apply U.ratio_eq pr ((j.e i).map_target hy)
  rw [U.section_value hy]
  rfl

/-- Holomorphic frame and group coordinates centered on a constant right translate. -/
def principalChart (i : κ) (k : η) (g : G) : OpenPartialHomeomorph P (ℂ × Z) where
  toFun := U.frameCoords pr i k g
  invFun := U.framePoint i k g
  source := {p : P | A.π p ∈ (j.e i).source ∧ U.ratio pr i p * g⁻¹ ∈ (H.c k).source}
  target := (j.e i).target ×ˢ (H.c k).target
  map_source' p hp := ⟨(j.e i).map_source hp.1,(H.c k).map_source hp.2⟩
  map_target' y hy := by
    change A.π (U.framePoint i k g y) ∈ (j.e i).source ∧
      U.ratio pr i (U.framePoint i k g y) * g⁻¹ ∈ (H.c k).source
    rw [U.framePoint_project hy.1,U.framePoint_ratio pr hy.1,mul_inv_cancel_right]
    exact ⟨(j.e i).map_target hy.1,(H.c k).map_target hy.2⟩
  left_inv' p hp := by
    change A.R ((H.c k).symm (H.c k (U.ratio pr i p * g⁻¹)) * g)
      (U.sectionAt i (A.π p)) = p
    rw [(H.c k).left_inv hp.2,inv_mul_cancel_right,U.recover pr _ _ hp.1]
  right_inv' y hy := by
    change (j.e i (A.π (U.framePoint i k g y)),H.c k (U.ratio pr i (U.framePoint i k g y) * g⁻¹)) = y
    rw [U.framePoint_project hy.1,U.framePoint_ratio pr hy.1,mul_inv_cancel_right,
      (H.c k).right_inv hy.2,(j.e i).right_inv hy.1]
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hc := (U.ratio_continuous pr i p hp.1).mul (continuousAt_const (y := g⁻¹))
    exact inter_mem (A.cπ.continuousAt.preimage_mem_nhds
      ((j.e i).open_source.mem_nhds hp.1)) (hc.preimage_mem_nhds
        ((H.c k).open_source.mem_nhds hp.2))
  open_target := (j.e i).open_target.prod (H.c k).open_target
  continuousOn_toFun p hp := by
    have hc := (U.ratio_continuous pr i p hp.1).mul (continuousAt_const (y := g⁻¹))
    apply ContinuousAt.continuousWithinAt
    exact ((((j.e i).continuousAt hp.1).comp A.cπ.continuousAt).prodMk_nhds
      (((H.c k).continuousAt hp.2).comp (f := fun q => U.ratio pr i q * g⁻¹) (x := p) hc))
  continuousOn_invFun y hy := by
    have hc : ContinuousAt (fun w : ℂ × Z => (H.c k).symm w.2 * g) y :=
      (((H.c k).symm.continuousAt hy.2).comp (f := Prod.snd) (x := y) continuousAt_snd).mul
        continuousAt_const
    have hs : ContinuousAt (fun w : ℂ × Z => U.σ i w.1) y :=
      (U.frame i _ hy.1).1.2.2.1.comp (f := Prod.fst) (x := y) continuousAt_fst
    exact (pr.joint.continuousAt.comp (f := fun w : ℂ × Z => ((H.c k).symm w.2 * g,U.σ i w.1))
      (hc.prodMk_nhds hs)).continuousWithinAt

theorem chart_cover (p : P) : ∃ i k g, p ∈ (U.principalChart pr i k g).source := by
  obtain ⟨i,hi⟩ := j.cover (A.π p)
  obtain ⟨k,hk⟩ := H.cover (U.ratio pr i p * (1 : G)⁻¹)
  exact ⟨i,k,1,hi,hk⟩

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
