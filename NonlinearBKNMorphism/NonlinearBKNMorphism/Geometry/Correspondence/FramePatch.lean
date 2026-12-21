import NonlinearBKNMorphism.Geometry.Correspondence.PathParallel

/-!
# Reduction charts from local frames on the suspension

A frame on an open base chart gives a product chart with any fiber
coordinate. We use the actual inverse frame in the quotient rather
than choosing product coordinates independently.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L


open Filter Global Hamiltonian
open GeometricData Sections
variable [Nonempty L.Y.carrier]
open NzLean.DifferentialGeometry.Lemma232

@[instance_reducible] private def patchQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance patchAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  patchQuotient _

set_option maxHeartbeats 900000

/-- A family of reduced frames on a coordinate domain of the base. -/
structure FramePatch (r : S) where
  e : ∀ s : S, FrameAt L form H s
  U : Set B
  openU : IsOpen U
  target : U ⊆ (chartAt B r).target
  read_smooth : ∀ x : X, (bundleP).f x ∈ (chartAt B r).source →
    chartAt B r ((bundleP).f x) ∈ U →
      ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ (FrameAt.read e) x
  coords_smooth : ∀ i : Y, ∀ z : A, z.1 ∈ U → z.2 ∈ (chartAt V i).target →
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (FrameAt.coords e r i) z

namespace FramePatch
variable {L form H} {r : K.S.carrier} (P : FramePatch L form H r)

def base : Set S := (chartAt B r).source ∩ (chartAt B r) ⁻¹' P.U

theorem base_open : IsOpen P.base :=
  (chartAt B r).isOpen_inter_preimage P.openU

def region (i : Y) : Set X :=
  (bundleP).f ⁻¹' P.base ∩ (FrameAt.read P.e) ⁻¹' (chartAt V i).source

def parameter (i : Y) (x : X) : A :=
  (chartAt B r ((bundleP).f x),chartAt V i (FrameAt.read P.e x))

theorem parameter_smooth (i : Y) (x : X) (hx : x ∈ P.region i) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (P.parameter i) x := by
  have h₁ := ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := ∞) (x := r)).contMDiffAt
    ((chartAt B r).open_source.mem_nhds hx.1.1)).comp x ((atlas K).project_smooth L x)
  have h₂ := ((contMDiffOn_chart (I := 𝓘(ℝ,V)) (n := ∞) (x := i)).contMDiffAt
    ((chartAt V i).open_source.mem_nhds hx.2)).comp x (P.read_smooth x hx.1.1 hx.1.2)
  exact h₁.prodMk_space h₂

theorem region_open (i : Y) : IsOpen (P.region i) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hf : Continuous (bundleP).f := ((atlas K).project_smooth L).continuous
  have hr := (P.read_smooth x hx.1.1 hx.1.2).continuousAt
  exact inter_mem ((P.base_open.preimage hf).mem_nhds hx.1)
    (hr.preimage_mem_nhds ((chartAt V i).open_source.mem_nhds hx.2))

theorem coord_project (i : Y) (z : A) :
    (bundleP).f (FrameAt.coords P.e r i z) = (chartAt B r).symm z.1 :=
  (P.e _).projects _

def chart (i : Y) : OpenPartialHomeomorph X A where
  toFun := P.parameter i
  invFun := FrameAt.coords P.e r i
  source := P.region i
  target := P.U ×ˢ (chartAt V i).target
  map_source' _ hx := ⟨hx.1.2,(chartAt V i).map_source hx.2⟩
  map_target' := by
    intro z hz
    have hb := P.target hz.1
    have hf := P.coord_project i z
    have hr : FrameAt.read P.e (FrameAt.coords P.e r i z) = (chartAt V i).symm z.2 :=
      FrameAt.read_eval _ _ _
    refine ⟨?_,?_⟩
    · change (bundleP).f (FrameAt.coords P.e r i z) ∈ P.base
      rw [hf]
      exact ⟨(chartAt B r).map_target hb,by
        change chartAt B r ((chartAt B r).symm z.1) ∈ P.U
        rw [(chartAt B r).right_inv hb]
        exact hz.1⟩
    · change FrameAt.read P.e (FrameAt.coords P.e r i z) ∈ (chartAt V i).source
      rw [hr]
      exact (chartAt V i).map_target hz.2
  left_inv' := by
    intro x hx
    change (P.e ((chartAt B r).symm (chartAt B r ((bundleP).f x)))).eval
      ((chartAt V i).symm (chartAt V i (FrameAt.read P.e x))) = x
    rw [(chartAt V i).left_inv hx.2]
    exact (congrArg (fun s => (P.e s).eval (FrameAt.read P.e x)) ((chartAt B r).left_inv hx.1.1)).trans
      (FrameAt.eval_read P.e x)
  right_inv' := by
    intro z hz
    have hr : FrameAt.read P.e (FrameAt.coords P.e r i z) = (chartAt V i).symm z.2 :=
      FrameAt.read_eval _ _ _
    change (chartAt B r ((bundleP).f (FrameAt.coords P.e r i z)),
      chartAt V i (FrameAt.read P.e (FrameAt.coords P.e r i z))) = z
    rw [P.coord_project,(chartAt B r).right_inv (P.target hz.1),hr,(chartAt V i).right_inv hz.2]
  open_source := P.region_open i
  open_target := P.openU.prod (chartAt V i).open_target
  continuousOn_toFun := fun _ hx => (P.parameter_smooth i _ hx).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hz =>
    (P.coords_smooth i _ hz.1 hz.2).continuousAt.continuousWithinAt

theorem chart_smooth (i : Y) :
    ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (P.chart i) (P.chart i).source :=
  fun x hx => (P.parameter_smooth i x hx).contMDiffWithinAt

theorem chart_inv_smooth (i : Y) :
    ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (P.chart i).symm (P.chart i).target :=
  fun z hz => (P.coords_smooth i z hz.1 hz.2).contMDiffWithinAt

theorem center {x : X} (hx : (bundleP).f x ∈ P.base) :
    x ∈ (P.chart (FrameAt.read P.e x)).source := ⟨hx,mem_chart_source _ _⟩

theorem smoothAt {s : S} (hs : s ∈ P.base) : FrameAt.SmoothAt P.e s where
  eval y := by
    let j := fun u : S => (chartAt B r u,chartAt V y y)
    have hj : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ j s := by
      have hconst : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ (fun _ : S => chartAt V y y) s :=
        contMDiffAt_const
      exact ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := ∞) (x := r)).contMDiffAt
        ((chartAt B r).open_source.mem_nhds hs.1)).prodMk_space hconst
    have hu := P.coords_smooth y (j s) hs.2 ((chartAt V y).map_source (mem_chart_source _ _))
    apply (hu.comp s hj).congr_of_eventuallyEq
    filter_upwards [(chartAt B r).open_source.eventually_mem hs.1] with u hu
    exact (FrameAt.center P.e hu y).symm
  inverse := by
    filter_upwards [P.base_open.eventually_mem hs] with t ht
    intro y
    have he : (bundleP).f ((P.e t).eval y) = t := (P.e t).projects y
    exact P.read_smooth _ (he.symm ▸ ht.1) (he.symm ▸ ht.2)

theorem first (i : Y) {x : X} (hx : x ∈ (P.chart i).source) (v : A) :
    (D A A (P.chart i) x v).1 = D B B (chartAt B r) ((bundleP).f x)
      (D A B (bundleP).f x v) := by
  have hd := (P.parameter_smooth i x hx).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) Prod.fst (P.parameter i x) :=
    differentiableAt_fst.mdifferentiableAt
  have hu := mfderiv_comp x hs hd
  have he : Prod.fst ∘ P.parameter i = chartAt B r ∘ (bundleP).f := rfl
  rw [he,mfderiv_comp _ ((mdifferentiable_chart _).mdifferentiableAt hx.1.1)
    (((atlas K).project_smooth L x).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv] at hu
  exact DFunLike.congr_fun hu.symm v

theorem inverse_deriv (i : Y) {x : X} (hx : x ∈ (P.chart i).source) (v : A) :
    D A A (P.chart i) x (D A A (P.chart i).symm (P.chart i x) v) = v := by
  let d := P.chart i
  have ht := d.map_source hx
  have he : d ∘ d.symm =ᶠ[𝓝 (d x)] id :=
    (d.open_target.eventually_mem ht).mono fun _ h => d.right_inv h
  have h := he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,A))
  have hf : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) d (d.symm (d x)) := by
    rw [d.left_inv hx]
    exact (P.parameter_smooth i x hx).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hf ((P.coords_smooth i _ ht.1 ht.2).mdifferentiableAt (by simp)),mfderiv_id] at h
  have he : D A A d (d.symm (d x)) (D A A d.symm (d x) v) = v :=
    DFunLike.congr_fun h v
  rw [d.left_inv hx] at he
  exact he

theorem slice (i : Y) {x : X} (hx : x ∈ (P.chart i).source) (z : V) :
    (bundleP).f ((P.chart i).symm ((P.chart i x).1,z)) = (bundleP).f x := by
  rw [show (P.chart i).symm ((P.chart i x).1,z) = FrameAt.coords P.e r i ((P.chart i x).1,z) from rfl,P.coord_project]
  exact (chartAt B r).left_inv hx.1.1

variable (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)

def sectionAt (s : S) : CompactFrames L form H eqv :=
  ⟨OrbitReduction.frame L.ρ (P.e s).p (P.e s).g,(P.e s).hg⟩

theorem section_projects (s : S) :
    (orbitReduction L form H eqv).π (P.sectionAt eqv s).val = s := (P.e s).hp

theorem represents (i : Y) {x : X} (hx : x ∈ (P.chart i).source) :
    associatedEquiv L x = Coupling.Associated.point G (P.sectionAt eqv ((bundleP).f x)).val
      ((chartAt V i).symm (P.chart i x).2) := by
  let s := (bundleP).f x
  have he : (chartAt V i).symm (P.chart i x).2 = FrameAt.read P.e x :=
    (chartAt V i).left_inv hx.2
  rw [he]
  refine (congrArg (associatedEquiv L) (FrameAt.eval_read P.e x)).symm.trans ?_
  exact (associatedEquiv_apply L (P.e s).p ((P.e s).g • FrameAt.read P.e x)).trans
    (OrbitReduction.associate_in_frame L.ρ _ _ _)

end FramePatch
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
