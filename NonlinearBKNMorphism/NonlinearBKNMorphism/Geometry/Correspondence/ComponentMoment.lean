import NonlinearBKNMorphism.Geometry.Correspondence.MatrixHamiltonian

/-!
# Averaging on components of a disconnected fibre

Pick one point in each component. Transporting this choice by all
elements of the compact group supplies an equivariant average which
is constant on each component, even for a disconnected group.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated.ComponentMoment

open MeasureTheory Filter Set Global
open scoped Manifold Topology ContDiff
open Graphs.Suspension.PathCover

variable {K Z Y V : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z K]
    [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V Y] [MulAction K Y]
    [IsManifold 𝓘(ℝ,V) 1 Y] [LocallyConnectedSpace Y] [Nonempty Y]

local notation "IY" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 900000

def origin (y : Y) : Y := ComponentSample.origin (Classical.choice (inferInstance : Nonempty Y)) y

omit [LocallyConnectedSpace Y] in
theorem origin_mem (y : Y) : origin y ∈ connectedComponent y :=
  ComponentSample.origin_mem _ _

omit [LocallyConnectedSpace Y] in
theorem origin_eq {y z : Y} (h : z ∈ connectedComponent y) : origin z = origin y :=
  ComponentSample.origin_eq _ h

theorem locally_constant : IsLocallyConstant (origin (Y := Y)) :=
  ComponentSample.locally_constant _

omit [LocallyConnectedSpace Y] [Nonempty Y] in
theorem subtract_constant {f g : Y → ℝ} (hf : ContMDiff IY IR ∞ f)
    (hg : ContMDiff IY IR ∞ g) (hd : ∀ y v, D V ℝ f y v = D V ℝ g y v)
    (y z : Y) (hy : y ∈ connectedComponent z) : f y - g y = f z - g z := by
  let u := fun t => f t - g t
  have hu : MDifferentiable IY IR u := (hf.sub hg).mdifferentiable (by simp)
  have hz (t : Y) : D V ℝ u t = 0 := by
    have he := mfderiv_sub (hf.mdifferentiable (by simp) t) (hg.mdifferentiable (by simp) t)
    exact he.trans (sub_eq_zero.mpr (ContinuousLinearMap.ext (hd t)))
  let l := Complex.ofRealCLM
  have hl := l.differentiable.mdifferentiable
  have h := Graphs.Suspension.locally_constant (hl.comp hu) (fun t => by
    rw [mfderiv_comp t (hl _) (hu t)]
    exact (congrArg ((D ℝ ℂ l (u t)).comp) (hz t)).trans (ContinuousLinearMap.comp_zero _))
  exact Complex.ofReal_injective (h.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [ContinuousSMul K Y]

def sample (k : K) (y : Y) := ComponentSample.sample (Classical.choice (inferInstance : Nonempty Y)) k y

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [LocallyConnectedSpace Y] in
theorem sample_mem (k : K) (y : Y) : sample k y ∈ connectedComponent y :=
  ComponentSample.sample_mem _ k y

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [LocallyConnectedSpace Y] in
theorem sample_eq (k : K) {y z : Y} (h : z ∈ connectedComponent y) :
    sample k z = sample k y :=
  ComponentSample.sample_eq _ k h

omit [IsManifold 𝓘(ℝ,V) 1 Y] in
theorem sample_integrable {f : Y → ℝ} (hf : ContMDiff IY IR ∞ f) (y : Y) :
    Integrable (fun k : K => f (sample k y)) Measure.haar :=
  (hf.continuous.comp (ComponentSample.continuous_sample _ y)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable (K)
def mean (f : Y → ℝ) (y : Y) := ⨍ k : K, f (sample k y) ∂Measure.haar
def center (f : Y → ℝ) (y : Y) := f y - mean K f y

theorem mean_constant (f : Y → ℝ) (y : Y) :
    mean K f =ᶠ[𝓝 y] fun _ => mean K f y := by
  filter_upwards [isOpen_connectedComponent.eventually_mem mem_connectedComponent] with z hz
  unfold mean
  simp only [sample_eq _ hz]

omit [IsManifold 𝓘(ℝ,V) 1 Y] in
theorem center_smooth {f : Y → ℝ} (hf : ContMDiff IY IR ∞ f) : ContMDiff IY IR ∞ (center K f) := by
  have hm : ContMDiff IY IR ∞ (mean K f) :=
    fun y => contMDiffAt_const.congr_of_eventuallyEq (mean_constant K f y)
  exact hf.sub hm

omit [IsManifold 𝓘(ℝ,V) 1 Y] in
theorem center_derivative {f : Y → ℝ} (hf : ContMDiff IY IR ∞ f) (y : Y) (v : V) :
    D V ℝ (center K f) y v = D V ℝ f y v := by
  have h : center K f =ᶠ[𝓝 y] fun z => f z - mean K f y :=
    (mean_constant K f y).mono fun z hz => congrArg (f z - ·) hz
  have he := mfderiv_sub (hf.mdifferentiable (by simp) y)
    (mdifferentiableAt_const (c := mean K f y))
  erw [mfderiv_const,sub_zero] at he
  exact DFunLike.congr_fun ((h.mfderiv_eq (I := IY) (I' := IR)).trans he) v

variable {K}

theorem center_unique {f g : Y → ℝ} (hf : ContMDiff IY IR ∞ f)
    (hg : ContMDiff IY IR ∞ g) (hd : ∀ y v, D V ℝ f y v = D V ℝ g y v)
    (y : Y) : center K f y = center K g y := by
  have he : (fun k : K => f (sample k y)) - (fun k : K => g (sample k y)) = fun _ => f y - g y :=
    funext fun k => subtract_constant hf hg hd _ y (sample_mem k y)
  have h : (⨍ k : K, f (sample k y) ∂Measure.haar) - (⨍ k : K, g (sample k y) ∂Measure.haar) =
      f y - g y := by
    rw [← average_sub (sample_integrable hf y) (sample_integrable hg y),he,average_const]
  unfold center mean
  linarith

omit [IsManifold 𝓘(ℝ,V) 1 Y] in
theorem center_add {f g : Y → ℝ} (hf : ContMDiff IY IR ∞ f) (hg : ContMDiff IY IR ∞ g)
    (y : Y) : center K (fun t => f t + g t) y = center K f y + center K g y := by
  unfold center mean
  have h : (⨍ k : K, f (sample k y) + g (sample k y) ∂Measure.haar) =
      (⨍ k : K, f (sample k y) ∂Measure.haar) + (⨍ k : K, g (sample k y) ∂Measure.haar) :=
    average_add (sample_integrable (K := K) hf y) (sample_integrable (K := K) hg y)
  rw [h]
  exact (sub_add_sub_comm _ _ _ _).symm

omit [LocallyConnectedSpace Y] [ContinuousSMul K Y] in
theorem center_smul (f : Y → ℝ) (c : ℝ) (y : Y) :
    center K (fun t => c • f t) y = c • center K f y := by
  simp only [center,mean,average_const_smul,smul_sub]

omit [LocallyConnectedSpace Y] [ContinuousSMul K Y] in
theorem center_translate (f : Y → ℝ) (k : K) (y : Y) :
    center K (fun t => f (k • t)) y = center K f (k • y) := by
  unfold center mean
  rw [average_eq,average_eq,
    ← integral_mul_left_eq_self (μ := Measure.haar) (fun l : K => f (sample l (k • y))) k]
  simp only [sample,ComponentSample.sample_smul]

variable [LieGroup 𝓘(ℝ,Z) ∞ K] [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ K Y]
    [FiniteDimensional ℝ Z]

/-- Exactness for each infinitesimal action suffices without a connectedness
or compactness hypothesis on the fibre. -/
def fromDirections (form : Y → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (sk : ∀ y v w, form y v w = -form y w v)
    (inv : ∀ (k : K) (y : Y) (v w : V), form (k • y)
      (D V V (fun z : Y => k • z) y v) (D V V (fun z : Y => k • z) y w) = form y v w)
    (hex : ∀ a : Z, ∃ f : Y → ℝ, ContMDiff IY IR ∞ f ∧
      ∀ y v, D V ℝ f y v = -form y (fundamental K Z V y a) v) :
    HamiltonianAction K Z Y V := by
  choose f smooth deriv using hex
  have hd (a) := (smooth a).mdifferentiable (by simp)
  let μ (y : Y) : Z →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun a => center K (f a) y
      map_add' := by
        intro a b
        refine Eq.trans ?_ (center_add (smooth a) (smooth b) y)
        refine center_unique (smooth _) ((smooth _).add (smooth _)) ?_ y
        intro z v
        have he : D V ℝ (f a + f b) z v = D V ℝ (f a) z v + D V ℝ (f b) z v :=
          DFunLike.congr_fun (mfderiv_add (hd a z) (hd b z)) v
        rw [he,deriv,deriv,deriv,map_add,map_add,LinearMap.add_apply,neg_add]
      map_smul' := by
        intro c a
        refine Eq.trans ?_ (center_smul (f a) c y)
        let l := c • ContinuousLinearMap.id ℝ ℝ
        have hl : ContMDiff IR IR ∞ l := l.contDiff.contMDiff
        refine center_unique (smooth (c • a)) (hl.comp (smooth a)) ?_ y
        intro z v
        have he : D V ℝ (l ∘ f a) z v = c • D V ℝ (f a) z v := by
          have he' := mfderiv_comp z (l.differentiable.mdifferentiable (f a z)) (hd a z)
          rw [mfderiv_eq_fderiv,l.hasFDerivAt.fderiv] at he'
          exact DFunLike.congr_fun he' v
        rw [he,deriv,deriv,map_smul,map_smul,LinearMap.smul_apply,smul_neg] }
  have hs (a : Z) : ContMDiff IY IR ∞ (fun t => μ t a) :=
    center_smooth K (smooth a)
  refine ⟨form,sk,μ,OrbitMoment.dual_smooth μ hs,?_,?_⟩
  · intro k y a
    refine Eq.trans (center_translate (f (adjoint Z k a)) k y).symm ?_
    let g := fun z : Y => k • z
    have hg : ContMDiff IY IY ∞ g :=
      (show ContMDiff IY 𝓘(ℝ,Z) ∞ (fun _ : Y => k) from contMDiff_const).smul contMDiff_id
    refine center_unique ((smooth _).comp hg) (smooth _) ?_ y
    intro z v
    have he := mfderiv_comp z (hd (adjoint Z k a) (g z)) (hg.mdifferentiable (by simp) z)
    refine (DFunLike.congr_fun he v).trans ?_
    change D V ℝ (f (adjoint Z k a)) (k • z) (D V V g z v) = D V ℝ (f a) z v
    unfold g
    rw [deriv,deriv,action_adjoint,inv]
  · intro y a v
    exact (center_derivative K (smooth a) y v).trans (deriv a y v)

end NonlinearBKNMorphism.Coupling.Associated.ComponentMoment

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open ReductiveGroup Global Hamiltonian
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] MatrixModel.topology MatrixModel.atlas
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

universe u
variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)

local notation "V" => L.Y.model
local notation "Y" => L.Y.carrier

open NonlinearBKNMorphism.ProjectiveMonodromy

theorem hasAction_of_component_directions
    (h : HamiltonianDirections L m.group m.form) : m.HasAction := by
  let F : Y → V →ₗ[ℝ] V →ₗ[ℝ] ℝ := fun y => bilinear (val m.kahler.asTwoForm y)
  have sk (y : Y) (v w : V) : F y v w = -F y w v := by
    change (m.form.eval (y,v,w)).im = -(m.form.eval (y,w,v)).im
    rw [m.kahler.hermitian y v w]
    simp
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨⟨F,sk,fun _ => 0,contMDiff_const,?_,?_⟩,fun _ _ _ => rfl⟩
    · exact fun _ y => isEmptyElim y
    · exact fun y => isEmptyElim y
  · let _ := ChartedSpace.locallyConnectedSpace L.Y.model L.Y.carrier
    exact ⟨ComponentMoment.fromDirections (K := m.group) (Z := m.algebra)
      F sk m.preserves (m.direction_moment h),fun _ _ _ => rfl⟩

theorem hasAction_iff_all_directions  :
    m.HasAction ↔ HamiltonianDirections L m.group m.form :=
  ⟨HasAction.directions,m.hasAction_of_component_directions⟩

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
