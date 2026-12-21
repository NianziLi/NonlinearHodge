import NonlinearBKNMorphism.Geometry.Linearization.HiggsFromCover
import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFrames

/-!
The holomorphic vertical tangent bundle along a Higgs section.
The transition function is the fiber derivative of the nonlinear overlap
evaluated along the graph. The frames are exactly those used to compute
the linearized Higgs field.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved

set_option maxHeartbeats 800000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {D : QuotientDbar P} {θ : AlmostHiggsField P}
  (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


variable (hθ : (realHiggs P θ).Integrable C.toCover)


variable (u : SmoothSection B V P.f) (hu : IsHiggsSection P u D θ)
    {i j : X} {s : S}

local notation "A" => C.product hC
local notation "Z" => C.higgsCharts hC u hθ

/-- The Jacobian in the fiber direction evaluated along the section. -/
def sectionChange (i j : X) (s : S) : V →L[ℂ] V :=
  verticalD ((A i).transition (A j)) ((A i).point u s)

theorem sectionChange_read (hi : s ∈ (A i).domain u) (hj : s ∈ (A j).domain u)
    (a : P.T10 (u.map s)) :
    C.sectionChange hC u i j s ((A i).frame hi a) = (A j).frame hj a := by
  have hj' : (A i).c.symm ((A i).point u s) ∈ (A j).c.source := by
    rw [(A i).point_inv hi]
    exact hj
  have e := ((A i).fiber_change (A j) ((A i).in_target hi) hj').1
  have he : ∀ b : P.T10 ((A i).c.symm ((A i).point u s)),
      C.sectionChange hC u i j s
        (readCoord (fiberComponentD B V (A i).g ((A i).c.symm ((A i).point u s))) b.val) =
        readCoord (fiberComponentD B V (A j).g ((A i).c.symm ((A i).point u s))) b.val :=
    fun b => (e.vertical b).symm
  rw [(A i).point_inv hi] at he
  exact he a

private theorem smooth_of_complex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    ContDiffAt ℂ ∞ f x := by
  let _ := FiniteDimensional.completeSpace ℂ F
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  have hd : DifferentiableOn ℂ f U := fun z hz =>
    (show DifferentiableAt ℂ f z from hu hz).differentiableWithinAt
  exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex ho hd).contDiffAt
    (ho.mem_nhds hx)

private theorem section_transition (hi : s ∈ (A i).domain u) (hj : s ∈ (A j).domain u) :
    ContDiffAt ℂ ∞ ((A i).transition (A j)) ((A i).point u s) := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hj' : (A i).c.symm ((A i).point u s) ∈ (A j).c.source := by
    rw [(A i).point_inv hi]
    exact hj
  have ht := (A i).in_target hi
  apply smooth_of_complex
  filter_upwards [(A i).c.open_target.eventually_mem ht,
    ((A i).c.symm.continuousAt ht).eventually ((A j).c.open_source.eventually_mem hj')]
    with z hz hz'
  exact ((C.atPoint i).holomorphic (C.atPoint j) (f := id) hz hz'
    mdifferentiableAt_id (by simp)).snd

include hθ hu in
theorem sectionChange_regular (hi : s ∈ (A i).domain u) (hj : s ∈ (A j).domain u) :
    ContMDiffAt IC 𝓘(ℂ,V →L[ℂ] V) ∞ (C.sectionChange hC u i j) s := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let F (t : B) := verticalD ((A i).transition (A j)) (t,(A i).localGraph u t)
  have hf : ContDiffAt ℂ ∞ F ((A i).d s) := by
    apply smooth_of_complex
    have hne : ∀ᶠ t in 𝓝 ((A i).d s), (A i).d.symm t ∈ (A j).domain u := by
      have d := ((A i).inv_hol ((A i).d.map_source ((A i).in_base hi))).continuousAt
      apply d.eventually
      rw [(A i).d.left_inv ((A i).in_base hi)]
      exact (A j).isOpen_domain u |>.eventually_mem hj
    filter_upwards [(A i).graph_near hi,hne] with t ht ht'
    rw [← ht.2]
    exact holomorphic_verticalD ((C.section_transition hC u ht.1 ht').of_le (by simp))
      ((Z).section_holomorphic hu ht.1)
  exact hf.comp_contMDiffAt
    ((C.adapted hC i).base_holomorphic.contMDiffAt ((A i).d.open_source.mem_nhds
      ((A i).in_base hi)))

/-- Holomorphic trivializations of the actual vertical tangent spaces. -/
def sectionFrames : Subfibrations.ComplexFrames B (fun s => P.T10 (u.map s)) V where
  source i := (A (u.map i)).domain u
  isOpen i := (A (u.map i)).isOpen_domain u
  mem i := C.mem (u.map i)
  frame i _ hi := (A (u.map i)).frame hi
  change i j := C.sectionChange hC u (u.map i) (u.map j)
  reads _ _ _ hi hj := C.sectionChange_read hC u hi hj
  regular _ _ _ hi hj := C.sectionChange_regular hC hθ u hu hi hj

local notation "F₀" => C.sectionFrames hC hθ u hu

/-- The positive linearized field transported to the fibers of the
holomorphic bundle. -/
def sectionHiggs (s : S) : B →ₗ[ℂ] Module.End ℂ ((F₀).core.Fiber s) where
  toFun b := ((F₀).identify s).toLinearMap.comp
    ((((Z).globalField hu s) b).comp ((F₀).identify s).symm.toLinearMap)
  map_add' b c := by
    ext a
    simp
  map_smul' z b := by
    ext a
    simp

local notation "Θ" => C.sectionHiggs hC hθ u hu

theorem sectionHiggs_apply (s : S) (b : B) (a : P.T10 (u.map s)) :
    Θ s b ((F₀).identify s a) = (F₀).identify s ((Z).globalField hu s b a) := by
  simp [sectionHiggs]

theorem sectionHiggs_commute (s : S) (b c : B) :
    (Θ s b).comp (Θ s c) = (Θ s c).comp (Θ s b) := by
  ext v
  obtain ⟨a,rfl⟩ := ((F₀).identify s).surjective v
  simp only [LinearMap.comp_apply, sectionHiggs_apply]
  exact congrArg ((F₀).identify s)
    (LinearMap.congr_fun ((Z).globalField_commute hu s b c) a)

/-- The local matrix of the transported field with respect to the
bundle trivializations. -/
theorem sectionHiggs_read (p : S) (hs : s ∈ (F₀).source p) (b : B)
    (a : (F₀).core.Fiber s) :
    ((F₀).core.localTriv p ⟨s,Θ s b a⟩).2 =
      (Z).matrix (u.map p) ((Z).baseFrame (u.map p) s hs b) ((Z).coord (u.map p) s)
        ((F₀).core.localTriv p ⟨s,a⟩).2 := by
  obtain ⟨v,rfl⟩ := ((F₀).identify s).surjective a
  rw [sectionHiggs_apply, (F₀).identify_local p s hs, (F₀).identify_local p s hs]
  exact (Z).globalField_read hu (i := u.map p) hs b v

end NonlinearBKNMorphism.Graphs.BaseCover
