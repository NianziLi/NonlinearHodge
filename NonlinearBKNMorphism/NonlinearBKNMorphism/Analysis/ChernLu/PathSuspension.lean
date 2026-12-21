import NonlinearBKNMorphism.Analysis.ChernLu.NormalCharts
import NonlinearBKNMorphism.Analysis.ChernLu.PathCountable
import NonlinearBKNMorphism.Analysis.ChernLu.NormalPullback
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection

/-!
# Holomorphic path-class covering

The canonical path-class cover inherits the analytic changes of charts
from the base. Both projection and each local branch are holomorphic.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Set NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff

universe u
namespace Canonical

variable {K : KahlerBase.{u}}

open PathCover in
theorem analytic_cover (K : KahlerBase.{u}) :
    IsManifold 𝓘(ℂ,K.S.model) ω (PathCover K) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let e := chartAt K.S.model (endpoint p)
  let d := chartAt K.S.model (endpoint q)
  have hs : ((chart p).symm.trans (chart q)).source ⊆ (e.symm.trans d).source := by
    intro z hz
    refine ⟨hz.1.1,?_⟩
    have h : (branch q).symm (branch p (e.symm z)) ∈ d.source := hz.2.2
    rwa [branch_symm,branch_right p hz.1.2] at h
  have hd : ContDiffOn ℂ ω (e.symm.trans d) (e.symm.trans d).source := by
    have h := (StructureGroupoid.compatible (contDiffGroupoid ω 𝓘(ℂ,K.S.model))
      (chart_mem_atlas K.S.model (endpoint p)) (chart_mem_atlas K.S.model (endpoint q))).1
    change ContDiffOn ℂ ω (e.symm.trans d)
      ((e.symm.trans d).source ∩ range (id : K.S.model → K.S.model)) at h
    rwa [range_id,inter_univ] at h
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,range_id,inter_univ]
  exact (hd.mono hs).congr (fun _ hz ↦ chart_change p q hz)

open PathCover in
theorem hol_projection (K : KahlerBase.{u}) :
    MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) (atlas K).π := by
  intro p
  let e := chartAt K.S.model (endpoint p)
  have h : (e ∘ endpoint ∘ (chart p).symm) =ᶠ[𝓝 (chart p p)] id := by
    filter_upwards [(chart p).open_target.eventually_mem
      ((chart p).map_source (mem_chart_source _ p))] with z hz
    change chartAt K.S.model (endpoint p) (endpoint ((chart p).symm z)) = _
    rw [← chart_apply p]
    exact (chart p).right_inv hz
  exact (mdifferentiableAt_iff _ _).mpr ⟨continuous_endpoint.continuousAt,
    (differentiableAt_id.congr_of_eventuallyEq h).differentiableWithinAt⟩

open PathCover in
theorem hol_branch (p : PathCover K) :
    MDifferentiableAt 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model) (branch p) (endpoint p) := by
  let e := chartAt K.S.model (endpoint p)
  have he : endpoint p ∈ e.source := mem_chart_source _ _
  have h : (chart (branch p (endpoint p)) ∘ branch p ∘ e.symm) =ᶠ[𝓝 (e (endpoint p))] id := by
    rw [PathCover.center]
    have hu : e.symm ⁻¹' (branch p).source ∈ 𝓝 (e (endpoint p)) :=
      (e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
        ((branch p).open_source.mem_nhds (by rw [e.left_inv he]; exact mem_branch p))
    filter_upwards [hu,e.open_target.mem_nhds (e.map_source he)] with z hz hz'
    change chart p (branch p (e.symm z)) = _
    rw [chart_apply,branch_right p hz]
    exact e.right_inv hz'
  exact (mdifferentiableAt_iff _ _).mpr ⟨(branch p).continuousAt (mem_branch p),
    (differentiableAt_id.congr_of_eventuallyEq h).differentiableWithinAt⟩

local instance countableCover (K : KahlerBase.{u}) : SecondCountableTopology (PathCover K) :=
  pathCountable K

abbrev cover (K : KahlerBase.{u}) :
    ComplexManifold.{u} where
  carrier := PathCover K
  model := K.S.model
  smoothAtlas := analytic_cover K

scoped instance continuous_deck (K : KahlerBase.{u}) : ContinuousConstSMul K.PiOne (PathCover K) :=
  ⟨PathCover.continuous_deck⟩

open CoverAtlas

/-- The action induced by the monodromy representation. -/
scoped instance action (L : ReductiveOfKahlerType K) : MulAction K.PiOne L.Y.carrier where
  smul := monodromy L
  one_smul := monodromy_one L
  mul_smul := monodromy_mul L

variable (L : ReductiveOfKahlerType K)

local instance underlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

abbrev D (K : KahlerBase.{u}) := PathCover.atlas K

def suspension :
    Schwarz.Suspension K.PiOne (cover K) L.Y ((D K).project L) where
  π := (D K).π
  onto := PathCover.surjective K
  invariant γ p := (D K).π_move γ p
  transitive p q h := CoverAtlas.transitive (p := (D K).label p) (q := (D K).label q) h
  display := (D K).point L
  projects := (D K).project_point L
  cover := (D K).onto L
  orbit γ p y := (D K).point_orbit L γ p y
  read := (D K).coord L
  inverse := (D K).inverse_near L

theorem coord_hol (p : PathCover K) (x : (D K).Space L)
    (hx : x ∈ ((D K).chart L p).source) :
    MDifferentiableAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,L.Y.model) ((D K).coord L p) x := by
  let s := (D K).project L x
  let y := (D K).coord L p x
  let e := (D K).localChart L p s y
  have he : x ∈ e.source := ⟨hx,mem_chart_source _ _,mem_chart_source _ _⟩
  have hm : ContMDiffAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,K.S.model × L.Y.model) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((D K).localChart_mem L p s y)) he
  have hf : MDifferentiableAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,L.Y.model) Prod.snd (e x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have hs : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (chartAt L.Y.model y).symm
      ((Prod.snd ∘ e) x) := symm_hol y ((chartAt L.Y.model y).map_source (mem_chart_source _ _))
  apply (hs.comp x (hf.comp x (hm.mdifferentiableAt (by simp)))).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem he] with a ha
  exact ((chartAt L.Y.model y).left_inv ha.2.2).symm

theorem point_hol :
    MDifferentiable (𝓘(ℂ,K.S.model).prod 𝓘(ℂ,L.Y.model)) 𝓘(ℂ,K.S.model × L.Y.model)
      (Function.uncurry ((D K).point L)) := by
  rintro ⟨p,y⟩
  let s := (D K).π p
  let a := chartAt K.S.model s
  let c := chartAt L.Y.model y
  let e := (D K).localChart L p s y
  have ha := chart_hol s (mem_chart_source K.S.model s)
  have hc := chart_hol y (mem_chart_source L.Y.model y)
  let g := fun z : PathCover K × L.Y.carrier => (a ((D K).π z.1), c z.2)
  have hg : MDifferentiableAt (𝓘(ℂ,K.S.model).prod 𝓘(ℂ,L.Y.model))
      𝓘(ℂ,K.S.model × L.Y.model) g (p,y) :=
    ((ha.comp p (hol_projection K p)).comp (p,y) mdifferentiableAt_fst).prodMk_space
      (hc.comp (p,y) mdifferentiableAt_snd)
  have hx : (D K).point L p y ∈ e.source := by
    refine ⟨(D K).sheet_center p,mem_chart_source K.S.model s,?_⟩
    change (D K).coord L p ((D K).point L p y) ∈ c.source
    rw [((D K).inverse_near L p).self_of_nhds]
    exact mem_chart_source _ _
  have hv : ∀ᶠ z in 𝓝 (p,y), e ((D K).point L z.1 z.2) = g z := by
    filter_upwards [continuousAt_fst.eventually ((D K).inverse_near L p)] with z hz
    exact Prod.ext rfl (congrArg c (hz _))
  have ht : g (p,y) ∈ e.target := hv.self_of_nhds ▸ e.map_source hx
  have he : ContMDiffAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,K.S.model × L.Y.model)
      ∞ e.symm (g (p,y)) := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas ((D K).localChart_mem L p s y)) ht
  apply ((he.mdifferentiableAt (by simp)).comp (p,y) hg).congr_of_eventuallyEq
  filter_upwards [hv,((D K).point_continuous L).continuousAt.eventually
    (e.open_source.eventually_mem hx)] with z hz hz'
  exact (e.left_inv hz').symm.trans (congrArg e.symm hz)

def charts : (suspension L).Charts K.S.model L.Y.model where
  projection := hol_projection K
  branch := (D K).branch
  center := (D K).center
  right := (D K).right
  local_inverse := hol_branch
  product := point_hol L
  coordinate p y := coord_hol L p ((D K).point L p y) ((D K).sheet_center p)

variable [Nonempty L.Y.carrier]

/-- The real connection already defined on the quotient is exactly
the connection used by the holomorphic coordinate computation. -/
theorem parallel : (suspension L).Parallel (PathCover.realConnection L) := by
  intro p y v
  have hf : MDifferentiableAt 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model × L.Y.model)
      (fun q => (D K).point L q y) p :=
    (point_hol L (p,y)).comp (f := fun q => (q,y)) p
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  refine (real_derivative hf v).symm.trans (((D K).parallel L p y v).trans ?_)
  exact congrArg ((D K).horizontal L ((D K).point L p y))
    (real_derivative (hol_projection K p) v)

/-- Isometry is the only further requirement on the monodromy.
Holomorphicity follows from the given representation. -/
def Preserves (η : Subfibrations.TwoForm L.Y.model L.Y.carrier) : Prop :=
  ∀ (γ : K.PiOne) y (v : L.Y.model),
    let F : L.Y.model →L[ℂ] L.Y.model := mfderiv 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model)
      (monodromy L γ) y
    Coupling.Global.val η (monodromy L γ y) ![F v, Complex.I • F v] =
      Coupling.Global.val η y ![v,Complex.I • v]

omit [Nonempty L.Y.carrier] in
theorem isometric {η : Subfibrations.TwoForm L.Y.model L.Y.carrier}
    (h : Preserves L η) : Isometric K.PiOne L.Y η := ⟨monodromy_hol L, h⟩

end Canonical
end NonlinearBKNMorphism.ChernLu.Normal

