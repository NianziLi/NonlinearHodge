import NonlinearBKNMorphism.Geometry.KahlerFibrations.RegularFrameCocycles
import NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {𝕜 B E S X Y H F : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [TopologicalSpace Y]
  [Group F] [Group H] [TopologicalSpace H] [ChartedSpace E H]
  {ρ : F →* (Y ≃ₜ Y)} {f : X → S} {A : FrameAtlas ρ f}

/-- Identification of the abstract structure group of a frame atlas with
a Lie group, with regular transition functions on the given base. -/
structure LieFrames (𝕜 B E H : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] [ChartedSpace B S]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] (A : FrameAtlas ρ f) where
  e : H ≃* F
  g : S → S → S → F
  ov : ∀ i j, ∀ s ∈ A.U i ∩ A.U j, ∀ y, A.j i s (ρ (g i j s) y) = A.j j s y
  reg : ∀ i j, ∀ s ∈ A.U i ∩ A.U j,
    ContMDiffAt 𝓘(𝕜,B) 𝓘(𝕜,E) ∞ (e.symm ∘ g i j) s

namespace LieFrames
variable (D : LieFrames 𝕜 B E H A)
local notation "IB" => 𝓘(𝕜,B)
local notation "J" => 𝓘(𝕜,E)
local notation "M" => 𝓘(𝕜,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(𝕜,B) (𝓘(𝕜,E))

/-- The actual frames, endowed below with the topology of the Lie charts. -/
structure Total (D : LieFrames 𝕜 B E H A) where
  frame : A.Frame

def base (p : D.Total) := A.proj p.frame
def coord (i : S) (p : D.Total) : H := D.e.symm (A.fiberCoord i p.frame)
def move (p : D.Total) (u : H) : D.Total := ⟨A.act p.frame (D.e u)⟩
def ev (w : D.Total × Y) := w.1.frame.val.2 w.2

def product (i : S) : PartialEquiv D.Total (S × H) where
  toFun p := (D.base p,D.coord i p)
  invFun z := ⟨A.unpack i (z.1,D.e z.2)⟩
  source := D.base ⁻¹' A.U i
  target := A.U i ×ˢ univ
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' z h := by
    change A.proj (A.unpack i (z.1,D.e z.2)) ∈ A.U i
    rw [A.unpack_eq i _ h.1]
    exact h.1
  left_inv' p hp := by
    change Total.mk (A.unpack i (D.base p,D.e (D.e.symm (A.fiberCoord i p.frame)))) = p
    rw [D.e.apply_symm_apply,A.unpack_eq i (D.base p,A.fiberCoord i p.frame) hp]
    exact congrArg Total.mk (A.fiberCoord_spec i p.frame hp)
  right_inv' z hz := by
    apply Prod.ext
    · change A.proj (A.unpack i (z.1,D.e z.2)) = z.1
      rw [A.unpack_eq i _ hz.1]
      rfl
    · change D.e.symm (A.fiberCoord i (A.unpack i (z.1,D.e z.2))) = z.2
      rw [A.fiberCoord_unpack i _ hz.1]
      exact D.e.symm_apply_apply _

theorem product_base (i : S) (z : S × H) (hz : z.1 ∈ A.U i) :
    D.base ((D.product i).symm z) = z.1 :=
  congrArg Prod.fst ((D.product i).right_inv ⟨hz,mem_univ _⟩)

theorem product_ev (i : S) (z : S × H) (hz : z.1 ∈ A.U i) (y : Y) :
    D.ev ((D.product i).symm z,y) = A.j i z.1 (ρ (D.e z.2) y) := by
  change (A.unpack i (z.1,D.e z.2)).val.2 y = _
  rw [A.unpack_eq i _ hz]
  rfl

theorem change_source (i j : S) :
    ((D.product j).symm.trans (D.product i)).source = (A.U i ∩ A.U j) ×ˢ univ := by
  ext z
  change (z ∈ A.U j ×ˢ (univ : Set H) ∧ D.base ((D.product j).symm z) ∈ A.U i) ↔ _
  constructor
  · rintro ⟨hz,h⟩
    rw [D.product_base _ _ hz.1] at h
    exact ⟨⟨h,hz.1⟩,hz.2⟩
  · intro hz
    exact ⟨⟨hz.1.2,hz.2⟩,by rw [D.product_base _ _ hz.1.2]; exact hz.1.1⟩

theorem change_eq (i j : S) (z : S × H) (hz : z.1 ∈ A.U i ∩ A.U j) :
    D.product i ((D.product j).symm z) = (z.1,D.e.symm (D.g i j z.1) * z.2) := by
  have h : (D.product j).symm z =
      (D.product i).symm (z.1,D.e.symm (D.g i j z.1) * z.2) := by
    apply Total.mk.injEq _ _ |>.mpr
    refine A.frame_ext ((D.product_base j z hz.2).trans
      (D.product_base i (z.1,D.e.symm (D.g i j z.1) * z.2) hz.1).symm) ?_
    intro y
    change D.ev ((D.product j).symm z,y) = D.ev ((D.product i).symm _,y)
    rw [D.product_ev j z hz.2,D.product_ev i (z.1,D.e.symm (D.g i j z.1) * z.2) hz.1]
    simp only [map_mul,D.e.apply_symm_apply,Homeomorph.mul_apply,D.ov i j _ hz]
  rw [h]
  exact (D.product i).right_inv ⟨hz.1,mem_univ _⟩

variable [LieGroup 𝓘(𝕜,E) ∞ H]

theorem change_reg (i j : S) (z : S × H) (hz : z.1 ∈ A.U i ∩ A.U j) :
    ContMDiffAt U U ∞ ((D.product i) ∘ (D.product j).symm) z := by
  have h : ContMDiffAt U U ∞ (fun v : S × H => (v.1,D.e.symm (D.g i j v.1) * v.2)) z :=
    contMDiffAt_fst.prodMk (((D.reg i j _ hz).comp z contMDiffAt_fst).mul contMDiffAt_snd)
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z).eventually
    (((A.hU i).inter (A.hU j)).mem_nhds hz)] with v hv
  exact D.change_eq i j v hv

def core : ChartedSpaceCore (S × H) D.Total where
  atlas := range D.product
  chartAt p := D.product (D.base p)
  mem_chart_source p := A.hcover _
  chart_mem_atlas p := ⟨_,rfl⟩
  open_source := by
    rintro _ _ ⟨j,rfl⟩ ⟨i,rfl⟩
    rw [D.change_source]
    exact ((A.hU i).inter (A.hU j)).prod isOpen_univ
  continuousOn_toFun := by
    rintro _ _ ⟨j,rfl⟩ ⟨i,rfl⟩ z hz
    rw [D.change_source] at hz
    exact (D.change_reg i j z hz.1).continuousAt.continuousWithinAt

instance : TopologicalSpace D.Total := D.core.toTopologicalSpace

abbrev prodCharts : ChartedSpace (S × H) D.Total := D.core.toChartedSpace

instance : ChartedSpace (B × E) D.Total :=
  letI := D.prodCharts
  ChartedSpace.comp (ModelProd B E) (S × H) D.Total

theorem smooth_product_center (p : D.Total) :
    ContMDiffAt M U ∞ (D.product (D.base p)) p := by
  let := D.prodCharts
  let : ChartedSpace (ModelProd B E) D.Total := ChartedSpace.comp (ModelProd B E) (S × H) D.Total
  rw [modelWithCornersSelf_prod]
  have hz := mem_chart_source (S × H) p
  apply contMDiffAt_iff.mpr
  refine ⟨(chartAt (S × H) p).continuousAt hz, ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := U) p] with z hz
    exact writtenInExtChartAt_chartAt_comp (I := U) p hz
  · exact ⟨_,rfl⟩

theorem smooth_inverse_center (p : D.Total) :
    ContMDiffAt U M ∞ (D.product (D.base p)).symm (D.product (D.base p) p) := by
  let := D.prodCharts
  let : ChartedSpace (ModelProd B E) D.Total := ChartedSpace.comp (ModelProd B E) (S × H) D.Total
  rw [modelWithCornersSelf_prod]
  let e := chartAt (S × H) p
  have hp := mem_chart_source (S × H) p
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuousAt (e.map_source hp), ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := U) p] with z hz
    exact writtenInExtChartAt_chartAt_symm_comp (I := U) p hz
  · exact ⟨_,rfl⟩

theorem smooth_base : ContMDiff M IB ∞ D.base := fun p => (D.smooth_product_center p).fst

theorem smooth_product (i : S) (p : D.Total) (hp : D.base p ∈ A.U i) :
    ContMDiffAt M U ∞ (D.product i) p := by
  let j := D.base p
  have h := D.change_reg i j (D.product j p) ⟨hp,A.hcover _⟩
  apply (h.comp p (D.smooth_product_center p)).congr_of_eventuallyEq
  filter_upwards [(D.smooth_base p).continuousAt.tendsto.eventually
    ((A.hU j).mem_nhds (A.hcover _))] with q hq
  exact (congrArg (D.product i) ((D.product j).left_inv hq)).symm

theorem smooth_inverse (i : S) (z : S × H) (hz : z.1 ∈ A.U i) :
    ContMDiffAt U M ∞ (D.product i).symm z := by
  let p := (D.product i).symm z
  let j := D.base p
  have hj : z.1 ∈ A.U j := (D.product_base i z hz) ▸ A.hcover (D.base p)
  have h := D.change_reg j i z ⟨hj,hz⟩
  apply ((D.smooth_inverse_center p).comp z h).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z).eventually
    (((A.hU i).inter (A.hU j)).mem_nhds ⟨hz,hj⟩)] with q hq
  have ht : D.base ((D.product i).symm q) ∈ A.U j := by
    rw [D.product_base _ _ hq.1]; exact hq.2
  exact ((D.product j).left_inv ht).symm

end LieFrames
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
