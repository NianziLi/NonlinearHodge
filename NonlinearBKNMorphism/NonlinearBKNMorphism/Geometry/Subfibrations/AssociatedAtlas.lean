import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedChart
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion

/-!
# Manifold atlases on associated bundles

Principal frames provide a product atlas on the orbit quotient. It is
smooth for smooth principal frames and complex for holomorphic transition
functions.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (D : Principal S G P E) (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

structure Atlas where
  frame : ∀ s, Frame D s
  action : HolomorphicAction G Y


namespace Atlas

variable {D Y} (C : Atlas D Y)

local instance productCharts (B V : ComplexManifold.{u}) :
    ChartedSpace (B.model × V.model) (B.carrier × V.carrier) :=
  prodChartedSpace B.model B.carrier V.model V.carrier

/-- Use the quotient topology. The frame system is part of the type
so that different atlases do not impose competing global instances. -/
def Space (_ : Atlas D Y) := Total D Y

instance : TopologicalSpace C.Space := inferInstanceAs (TopologicalSpace (Total D Y))
instance : T2Space C.Space := hausdorff D Y C.action
instance : SecondCountableTopology C.Space := secondCountable D Y C.action

def proj : C.Space → S.carrier := f D Y

def product (s : S.carrier) : OpenPartialHomeomorph C.Space (S.carrier × Y.carrier) :=
  chart D Y (C.frame s) C.action

def localChart (s : S.carrier) (p : S.carrier × Y.carrier) :
    OpenPartialHomeomorph C.Space (S.model × Y.model) :=
  (C.product s).trans (chartAt (S.model × Y.model) p)

instance charts : ChartedSpace (S.model × Y.model) C.Space where
  atlas := {e | ∃ s p, e = C.localChart s p}
  chartAt x := C.localChart (C.proj x) (C.product (C.proj x) x)
  mem_chart_source x := ⟨(C.frame (C.proj x)).mem,
    mem_chart_source (S.model × Y.model) (C.product (C.proj x) x)⟩
  chart_mem_atlas _ := ⟨_,_,rfl⟩

theorem localChart_mem (s : S.carrier) (p : S.carrier × Y.carrier) :
    C.localChart s p ∈ atlas (S.model × Y.model) C.Space := ⟨s,p,rfl⟩

theorem project_product (s : S.carrier) (x : C.Space) :
    (C.product s x).1 = C.proj x := rfl

theorem project_inverse (s : S.carrier) (z : S.carrier × Y.carrier)
    (hz : z.1 ∈ (C.frame s).dom) :
    C.proj ((C.product s).symm z) = z.1 := (C.frame s).over z.1 hz

theorem product_cover (x : C.Space) : x ∈ (C.product (C.proj x)).source :=
  (C.frame _).mem

theorem product_source (s : S.carrier) (x : C.Space) :
    x ∈ (C.product s).source ↔ C.proj x ∈ (C.frame s).dom := Iff.rfl

theorem change (s t : S.carrier) {z : S.carrier × Y.carrier}
    (hs : z.1 ∈ (C.frame s).dom) (ht : z.1 ∈ (C.frame t).dom) :
    (C.product t) ∘ (C.product s).symm =ᶠ[𝓝 z]
      fun w => (w.1,(C.frame t).coord ((C.frame s).sec w.1) • w.2) :=
  chart_transition_germ D Y _ C.action _ z hs ht


section Model

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 S.model] [NormedSpace 𝕜 Y.model]
    [IsManifold 𝓘(𝕜,S.model) ∞ S.carrier] [IsManifold 𝓘(𝕜,Y.model) ∞ Y.carrier]

local notation "M" => 𝓘(𝕜,S.model × Y.model)

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
private theorem productManifold :
    IsManifold M ∞ (S.carrier × Y.carrier) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod S.carrier Y.carrier

theorem manifold_of_change
    (h : ∀ s t (z : S.carrier × Y.carrier),
      z.1 ∈ (C.frame s).dom → z.1 ∈ (C.frame t).dom →
      ContMDiffAt M M ∞ ((C.product t) ∘ (C.product s).symm) z) :
    IsManifold M ∞ C.Space := by
  let _ := productManifold (S := S) (Y := Y) 𝕜
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨s,p,rfl⟩ ⟨t,q,rfl⟩ w hw
  let e := chartAt (S.model × Y.model) p
  let k := chartAt (S.model × Y.model) q
  let z := e.symm w
  have he : w ∈ e.target := hw.1.1.1
  have hs : z.1 ∈ (C.frame s).dom := hw.1.1.2.1
  have ht : C.proj ((C.product s).symm z) ∈ (C.frame t).dom := hw.1.2.1
  rw [C.project_inverse s z hs] at ht
  have hk : (C.product t) ((C.product s).symm z) ∈ k.source := hw.1.2.2
  have hd : ContMDiffAt M M ∞ e.symm w := contMDiffOn_chart_symm.contMDiffAt
    (e.open_target.mem_nhds he)
  have hu : ContMDiffAt M M ∞ k (C.product t ((C.product s).symm z)) :=
    contMDiffOn_chart.contMDiffAt (k.open_source.mem_nhds hk)
  exact (contMDiffAt_iff_contDiffAt.mp (hu.comp w ((h s t z hs ht).comp w hd))).contDiffWithinAt


variable [IsManifold 𝓘(𝕜,S.model × Y.model) ∞ C.Space]

theorem forward (s : S.carrier) {x : C.Space} (hx : x ∈ (C.product s).source) :
    ContMDiffAt M M ∞ (C.product s) x := by
  let _ := productManifold (S := S) (Y := Y) 𝕜
  let p := C.product s x
  let d := chartAt (S.model × Y.model) p
  let e := C.localChart s p
  have hp : p ∈ d.source := mem_chart_source _ _
  have hh : x ∈ e.source := ⟨hx,hp⟩
  have hf : ContMDiffAt M M ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (C.localChart_mem s p)) hh
  have hi : ContMDiffAt M M ∞ d.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hp))
  apply (hi.comp x hf).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hh] with y hy
  exact (d.left_inv hy.2).symm

theorem inverse (s : S.carrier) {z : S.carrier × Y.carrier}
    (hz : z ∈ (C.product s).target) :
    ContMDiffAt M M ∞ (C.product s).symm z := by
  let _ := productManifold (S := S) (Y := Y) 𝕜
  let d := chartAt (S.model × Y.model) z
  let e := C.localChart s z
  have hd : z ∈ d.source := mem_chart_source _ _
  have he : d z ∈ e.target := by
    refine ⟨d.map_source hd,?_⟩
    change d.symm (d z) ∈ (C.product s).target
    rwa [d.left_inv hd]
  have hf : ContMDiffAt M M ∞ d z := contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
  have hi : ContMDiffAt M M ∞ e.symm (d z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (C.localChart_mem s z)) he
  apply (hi.comp z hf).congr_of_eventuallyEq
  filter_upwards [d.open_source.eventually_mem hd] with w hw
  exact congrArg (C.product s).symm (d.left_inv hw).symm

end Model


theorem manifold (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 S.model] [NormedSpace 𝕜 Y.model] [NormedSpace 𝕜 G.model]
    [IsManifold 𝓘(𝕜,S.model) ∞ S.carrier] [IsManifold 𝓘(𝕜,Y.model) ∞ Y.carrier]
    (ha : ContMDiff 𝓘(𝕜,G.model × Y.model) 𝓘(𝕜,Y.model) ∞
      (fun z : G.carrier × Y.carrier => z.1 • z.2))
    (hg : ∀ s t, ContMDiffOn 𝓘(𝕜,S.model) 𝓘(𝕜,G.model) ∞
      ((C.frame t).coord ∘ (C.frame s).sec) ((C.frame s).dom ∩ (C.frame t).dom)) :
    IsManifold 𝓘(𝕜,S.model × Y.model) ∞ C.Space := by
  apply C.manifold_of_change 𝕜
  intro s t z hs ht
  rw [modelWithCornersSelf_prod]
  rw [modelWithCornersSelf_prod] at ha
  have h := (hg s t).contMDiffAt (((C.frame s).open_dom.inter (C.frame t).open_dom).mem_nhds
    (show z.1 ∈ (C.frame s).dom ∩ (C.frame t).dom from ⟨hs,ht⟩))
  have h₁ : ContMDiffAt (ModelWithCorners.prod 𝓘(𝕜,S.model) 𝓘(𝕜,Y.model))
      𝓘(𝕜,S.model) ∞ Prod.fst z := contMDiff_fst.contMDiffAt
  have h₂ : ContMDiffAt (ModelWithCorners.prod 𝓘(𝕜,S.model) 𝓘(𝕜,Y.model))
      𝓘(𝕜,Y.model) ∞ Prod.snd z := contMDiff_snd.contMDiffAt
  exact (h₁.prodMk ((ha _).comp z ((h.comp z h₁).prodMk h₂))).congr_of_eventuallyEq
    (C.change s t hs ht)

include C in
theorem action_smooth : ContMDiff 𝓘(ℂ,G.model × Y.model) 𝓘(ℂ,Y.model) ∞
    (fun z : G.carrier × Y.carrier => z.1 • z.2) := by
  let _ := productManifold (S := G) (Y := Y) ℂ
  have h := C.action
  unfold HolomorphicAction at h
  rw [← modelWithCornersSelf_prod] at h
  exact holomorphic_smooth h

class Holomorphic (C : Atlas D Y) : Prop where
  changeHol : ∀ s t, MDifferentiableOn 𝓘(ℂ,S.model) 𝓘(ℂ,G.model)
    ((C.frame t).coord ∘ (C.frame s).sec) ((C.frame s).dom ∩ (C.frame t).dom)

instance complexManifold [C.Holomorphic] :
    IsManifold 𝓘(ℂ,S.model × Y.model) ∞ C.Space :=
  C.manifold ℂ C.action_smooth fun s t =>
    holomorphic_smoothOn ((C.frame s).open_dom.inter (C.frame t).open_dom)
      (Holomorphic.changeHol (C := C) s t)

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

instance realManifold : IsManifold 𝓘(ℝ,S.model × Y.model) ∞ C.Space := by
  let _ := realAtlasOfComplex S.model S.carrier
  let _ := realAtlasOfComplex Y.model Y.carrier
  apply C.manifold ℝ (smooth_of_complex C.action_smooth)
  intro s t
  apply (C.frame t).smooth_coord.comp ((C.frame s).smooth_sec.mono inter_subset_left)
  intro z hz
  change D.proj ((C.frame s).sec z) ∈ (C.frame t).dom
  rw [(C.frame s).over z hz.1]
  exact hz.2


theorem trivialization (s : S.carrier) :
    SmoothTrivialization (B := S.model) (V := Y.model) C.proj (C.frame s).dom
      (C.product s) where
  open_base := (C.frame s).open_dom
  source_eq := rfl
  target_eq := rfl
  over_base _ _ := rfl
  forward_smooth t y := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (C.localChart_mem s (t,y)))
  inverse_smooth t y := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,S.model × Y.model)) (n := ∞)
        (C.localChart_mem s (t,y)))
    exact h.mono fun _ hw => ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩

theorem smooth_proj :
    ContMDiff 𝓘(ℝ,S.model × Y.model) 𝓘(ℝ,S.model) ∞ C.proj := by
  let _ := realAtlasOfComplex S.model S.carrier
  let _ := realAtlasOfComplex Y.model Y.carrier
  intro x
  have h := C.forward ℝ _ (C.product_cover x)
  rw [modelWithCornersSelf_prod] at h
  rw [modelWithCornersSelf_prod]
  exact contMDiffAt_fst.comp x h

omit [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] in
theorem holomorphic_proj [C.Holomorphic] :
    MDifferentiable 𝓘(ℂ,S.model × Y.model) 𝓘(ℂ,S.model) C.proj := by
  intro x
  have h := C.forward ℂ _ (C.product_cover x)
  rw [modelWithCornersSelf_prod] at h
  rw [modelWithCornersSelf_prod]
  exact mdifferentiableAt_fst.comp x (h.mdifferentiableAt (by simp))

variable [C.Holomorphic] [Nonempty Y.carrier] [FiniteDimensional ℝ Y.model]
    [IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier]

def bundle : ComplexFiberBundleOver S.model Y.model C.Space S.carrier Y.carrier :=
  let _ := realAtlasOfComplex S.model S.carrier
  Graphs.Suspension.HolomorphicSubmersion.bundle C.proj C.holomorphic_proj
    (projection_surjective D Y) C.smooth_proj
    (fun s => ⟨(C.frame s).dom,C.product s,(C.frame s).mem,C.trivialization s⟩)

end Atlas
end NonlinearBKNMorphism.Subfibrations.Associated
