import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Normalizing the comoment for an associated bundle

Remark 4.3, with the conventions of Li-Sheng, Proposition 4.24. The
infinitesimal action uses the inverse orbit map, while the adjoint action
uses conjugation. We choose one point in each connected component and
average its translates by the compact group. This preserves equivariance
and annihilates the kernel of the infinitesimal action, even when the
fiber is disconnected and the group permutes its components.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open MeasureTheory Filter Set
open scoped Manifold Topology ContDiff

namespace ComponentSample

variable {Y : Type*} [TopologicalSpace Y]

open scoped Classical in
/-- A point in each component, retaining the given anchor in its own component. -/
def origin (o y : Y) : Y :=
  letI : Nonempty Y := ⟨o⟩
  if o ∈ connectedComponent y then o else Classical.epsilon fun z => z ∈ connectedComponent y

theorem origin_mem (o y : Y) : origin o y ∈ connectedComponent y := by
  unfold origin
  split
  · assumption
  · exact Classical.epsilon_spec ⟨y,mem_connectedComponent⟩

theorem origin_eq (o : Y) {y z : Y} (h : z ∈ connectedComponent y) :
    origin o z = origin o y := by
  unfold origin
  rw [connectedComponent_eq h]

theorem origin_constant [PreconnectedSpace Y] (o y : Y) : origin o y = o := by
  simp [origin,PreconnectedSpace.connectedComponent_eq_univ]

theorem locally_constant [LocallyConnectedSpace Y] (o : Y) : IsLocallyConstant (origin o) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  exact (isOpen_connectedComponent.eventually_mem mem_connectedComponent).mono
    fun _ h => origin_eq o h

variable {K : Type*} [Group K] [MulAction K Y]

/-- Transport the chosen point of the inverse image component back to the current one. -/
def sample (o : Y) (k : K) (y : Y) := k • origin o (k⁻¹ • y)

theorem sample_smul (o : Y) (g k : K) (y : Y) :
    sample o (g * k) (g • y) = g • sample o k y := by
  simp only [sample,mul_inv_rev,mul_smul,inv_smul_smul]

variable [TopologicalSpace K] [ContinuousSMul K Y]

theorem sample_mem (o : Y) (k : K) (y : Y) : sample o k y ∈ connectedComponent y := by
  have h := (show Continuous (fun z : Y => k • z) from
    continuous_const.smul continuous_id).mapsTo_connectedComponent _ (origin_mem o (k⁻¹ • y))
  simpa only [sample,smul_inv_smul] using h

theorem sample_eq (o : Y) (k : K) {y z : Y} (h : z ∈ connectedComponent y) :
    sample o k z = sample o k y := by
  have ht := (show Continuous (fun u : Y => k⁻¹ • u) from
    continuous_const.smul continuous_id).mapsTo_connectedComponent _ h
  exact congrArg (fun w : Y => k • w) (origin_eq o ht)

theorem continuous_sample [LocallyConnectedSpace Y] [IsTopologicalGroup K] (o y : Y) :
    Continuous (fun k : K => sample o k y) :=
  continuous_id.smul ((locally_constant o).continuous.comp (continuous_inv.smul continuous_const))

end ComponentSample

variable {K L Y E : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [MulAction K Y]

private theorem locally_constant [IsManifold 𝓘(ℝ,E) 1 Y] {u : Y → ℝ}
    (h : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u)
    (hz : ∀ y, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) u y = 0) : IsLocallyConstant u := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  let e := chartAt E y
  have hd (z : E) (he : z ∈ e.target) : HasFDerivAt (u ∘ e.symm) (0 : E →L[ℝ] ℝ) z := by
    have he' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z :=
      (mdifferentiable_chart _).symm.mdifferentiableAt he
    have hu := (h (e.symm z)).hasMFDerivAt
    rw [hz] at hu
    have h' : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (u ∘ e.symm) z 0 := by
      simpa only [ContinuousLinearMap.zero_comp] using hu.comp z he'.hasMFDerivAt
    exact h'.hasFDerivAt
  let U := e.target ∩ (u ∘ e.symm) ⁻¹' {u y}
  have ho : IsOpen U := e.open_target.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun z h => (hd z h).differentiableAt.differentiableWithinAt) (fun z h => (hd z h).fderiv) _
  have hy : y ∈ e.source := mem_chart_source _ _
  have he : e y ∈ U := ⟨e.map_source hy, by
    change u (e.symm (e y)) = u y
    rw [e.left_inv hy]⟩
  filter_upwards [(e.isOpen_inter_preimage ho).mem_nhds
    (show y ∈ e.source ∩ e ⁻¹' U from ⟨hy, he⟩)] with z hz
  have hp : u (e.symm (e z)) = u y := hz.2.2
  rwa [e.left_inv hz.1] at hp

def adjoint (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    (k : K) : L →L[ℝ] L :=
  mfderiv 𝓘(ℝ,L) 𝓘(ℝ,L) (fun g : K => k * g * k⁻¹) 1

def fundamental (K L E : Type*) [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y] [MulAction K Y]
    (y : Y) : L →L[ℝ] E :=
  mfderiv 𝓘(ℝ,L) 𝓘(ℝ,E) (fun g : K => g⁻¹ • y) 1

def commutator (K : Type*) [Group K] [TopologicalSpace K] [ChartedSpace L K]
    (a b : L) : L :=
  mfderiv 𝓘(ℝ,L) 𝓘(ℝ,L) (fun k : K => adjoint L k b) 1 a


/-- The Hamiltonian equation and coadjoint equivariance refer to the
actual derivatives of the group action. No effectiveness is assumed. -/
structure HamiltonianAction (K L Y E : Type*) [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [MulAction K Y] where
  form : Y → E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  skew : ∀ y v w, form y v w = -form y w v
  μ : Y → L →L[ℝ] ℝ
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ μ
  equivariant : ∀ k : K, ∀ y a, μ (k • y) (adjoint L k a) = μ y a
  moment : ∀ y a (v : E),
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z a) y v = -form y (fundamental K L E y a) v

namespace HamiltonianAction

variable (M : HamiltonianAction K L Y E)

def action (K L Y E : Type*) [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [MulAction K Y] : L →ₗ[ℝ] (Y → E) where
  toFun a y := fundamental K L E y a
  map_add' a b := funext fun y => map_add (fundamental K L E y) a b
  map_smul' r a := funext fun y => map_smul (fundamental K L E y) r a

theorem kernel_locally_constant [IsManifold 𝓘(ℝ,E) 1 Y]
    {a : L} (ha : a ∈ LinearMap.ker (action K L Y E)) :
    IsLocallyConstant (fun y => M.μ y a) := by
  have hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun t => M.μ t a) :=
    (M.smooth.clm_apply contMDiff_const).mdifferentiable (by simp)
  have hz (t : Y) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun r => M.μ r a) t = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have ht : fundamental K L E t a = 0 := congrFun (LinearMap.mem_ker.mp ha) t
    exact (M.moment t a v).trans (by rw [ht, map_zero]; exact neg_zero)
  exact locally_constant hf hz

theorem constant_kernel [IsManifold 𝓘(ℝ,E) 1 Y] [PreconnectedSpace Y]
    {a : L} (ha : a ∈ LinearMap.ker (action K L Y E)) (y z : Y) : M.μ y a = M.μ z a :=
  (M.kernel_locally_constant ha).apply_eq_of_preconnectedSpace y z


/-- Differentiating coadjoint equivariance at the identity gives the
infinitesimal comoment identity, with the sign of the inverse orbit. -/
theorem bracket (y : Y) (a b : L)
    (ho : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,E) (fun g : K => g⁻¹ • y) 1)
    (ha : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,L) (fun g : K => adjoint L g b) 1) :
    M.μ y (commutator K a b) = M.form y (fundamental K L E y a) (fundamental K L E y b) := by
  let φ : K → Y := fun g => g⁻¹ • y
  let α : K → L := fun g => adjoint L g b
  let m : Y → ℝ := fun z => M.μ z b
  have h : M.μ y ∘ α = m ∘ φ := by
    funext g
    simpa only [Function.comp_apply, α, m, φ, smul_inv_smul] using M.equivariant g (g⁻¹ • y) b
  have hm : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) m :=
    (M.smooth.clm_apply contMDiff_const).mdifferentiable (by simp)
  have hd : MDifferentiable 𝓘(ℝ,L) 𝓘(ℝ,ℝ) (M.μ y) := (M.μ y).differentiable.mdifferentiable
  have e := mfderiv_comp 1 (hd (α 1)) (show MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,L) α 1 from ha)
  rw [h, mfderiv_comp 1 (hm (φ 1)) (show MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,E) φ 1 from ho),
    mfderiv_eq_fderiv, (M.μ y).hasFDerivAt.fderiv] at e
  let d (z : Y) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) m z
  have eq : M.μ y (commutator K a b) = d (φ 1) (fundamental K L E y a) :=
    DFunLike.congr_fun e.symm a
  rw [show φ 1 = y by simp [φ]] at eq
  exact eq.trans ((M.moment y b _).trans (M.skew y _ _).symm)


variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [ContinuousSMul K Y] [FiniteDimensional ℝ L] (o : Y)

private def averageAlong (p : K → Y) (hp : Continuous p) : L →L[ℝ] ℝ := by
  have hi (a : L) : Integrable (fun k : K => M.μ (p k) a) Measure.haar :=
    ((M.smooth.continuous.comp hp).clm_apply
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let t : L →ₗ[ℝ] ℝ :=
    { toFun := fun a => ⨍ k : K, M.μ (p k) a ∂Measure.haar
      map_add' := fun a b => by
        simp only [map_add]
        exact average_add (hi a) (hi b)
      map_smul' := fun r a => by
        simp only [map_smul, RingHom.id_apply]
        exact average_const_smul Measure.haar r _ }
  exact t.toContinuousLinearMap

/-- Haar average over the orbit of the chosen point. -/
def shift : L →L[ℝ] ℝ :=
  M.averageAlong (fun k => k • o) (continuous_id.smul continuous_const)

theorem shift_apply (a : L) :
    M.shift o a = ⨍ k : K, M.μ (k • o) a ∂Measure.haar := rfl

theorem shift_invariant (g : K) (a : L) : M.shift o (adjoint L g a) = M.shift o a := by
  rw [shift_apply, shift_apply, average_eq, average_eq,
    ← integral_mul_left_eq_self (μ := Measure.haar) (fun k : K => M.μ (k • o) (adjoint L g a)) g]
  simp only [mul_smul, M.equivariant]


open ComponentSample

/-- A locally constant covector on the fiber, equivariant under the entire group. -/
def componentShift (y : Y) : L →L[ℝ] ℝ :=
  let _ := ChartedSpace.locallyConnectedSpace E Y
  M.averageAlong (fun k => sample o k y) (continuous_sample o y)

theorem componentShift_apply (y : Y) (a : L) :
    M.componentShift o y a = ⨍ k : K, M.μ (sample o k y) a ∂Measure.haar := rfl

theorem componentShift_eventually (y : Y) :
    M.componentShift o =ᶠ[𝓝 y] fun _ => M.componentShift o y := by
  let _ := ChartedSpace.locallyConnectedSpace E Y
  filter_upwards [isOpen_connectedComponent.eventually_mem mem_connectedComponent] with z hz
  apply ContinuousLinearMap.ext
  intro a
  simp only [componentShift_apply,sample_eq o _ hz]

theorem componentShift_equivariant (g : K) (y : Y) (a : L) :
    M.componentShift o (g • y) (adjoint L g a) = M.componentShift o y a := by
  rw [componentShift_apply,componentShift_apply,average_eq,average_eq,
    ← integral_mul_left_eq_self (μ := Measure.haar)
      (fun k : K => M.μ (sample o k (g • y)) (adjoint L g a)) g]
  simp only [sample_smul, M.equivariant]

theorem componentShift_eq_shift [PreconnectedSpace Y] (y : Y) :
    M.componentShift o y = M.shift o := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [componentShift_apply,shift_apply,sample,origin_constant]

/-- The normalized moment map is again smooth, Hamiltonian and
coadjoint-equivariant. -/
def normalized : HamiltonianAction K L Y E where
  form := M.form
  skew := M.skew
  μ y := M.μ y - M.componentShift o y
  smooth := M.smooth.sub (show ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,L →L[ℝ] ℝ) ∞ (M.componentShift o) from
    fun y => contMDiffAt_const.congr_of_eventuallyEq (M.componentShift_eventually o y))
  equivariant k y a := by
    simp only [sub_apply, M.equivariant, M.componentShift_equivariant]
  moment y a v := by
    have hr : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun t => M.μ t a) :=
      (M.smooth.clm_apply contMDiff_const).mdifferentiable (by simp)
    have he : (fun t => (M.μ t - M.componentShift o t) a) =ᶠ[𝓝 y]
        fun t => M.μ t a - M.componentShift o y a :=
      (M.componentShift_eventually o y).mono fun t h =>
        congrArg (M.μ t a - ·) (DFunLike.congr_fun h a)
    have h := mfderiv_sub (hr y) (mdifferentiableAt_const (c := M.componentShift o y a))
    erw [mfderiv_const, sub_zero] at h
    exact (DFunLike.congr_fun ((he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))).trans h) v).trans
      (M.moment y a v)

theorem normalized_of_preconnected [PreconnectedSpace Y] (y : Y) :
    (M.normalized o).μ y = M.μ y - M.shift o := by
  change M.μ y - M.componentShift o y = _
  rw [componentShift_eq_shift]

variable [IsManifold 𝓘(ℝ,E) 1 Y]

theorem annihilates (y : Y) {a : L} (ha : a ∈ LinearMap.ker (action K L Y E)) :
    (M.normalized o).μ y a = 0 := by
  change M.μ y a - M.componentShift o y a = 0
  have hc (k : K) : M.μ (sample o k y) a = M.μ y a :=
    (M.kernel_locally_constant ha).apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (sample_mem o k y) mem_connectedComponent
  rw [componentShift_apply,funext hc,average_const,sub_self]

omit [TopologicalSpace Y] [ChartedSpace E Y] [FiniteDimensional ℝ L]
    [IsManifold 𝓘(ℝ,E) 1 Y] in
private theorem onto_range (T : L →ₗ[ℝ] (Y → E)) : Function.Surjective T.rangeRestrict := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

private theorem kills (y : Y) :
    LinearMap.ker (action K L Y E).rangeRestrict ≤ LinearMap.ker ((M.normalized o).μ y).toLinearMap := by
  intro a ha
  have he : (action K L Y E).rangeRestrict a = 0 := LinearMap.mem_ker.mp ha
  exact M.annihilates o y (LinearMap.mem_ker.mpr (congrArg Subtype.val he))

def effective (y : Y) : LinearMap.range (action K L Y E) →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective (onto_range (action K L Y E))
    ⟨((M.normalized o).μ y).toLinearMap, M.kills o y⟩

theorem effective_apply (y : Y) (a : L) :
    M.effective o y ((action K L Y E).rangeRestrict a) = (M.normalized o).μ y a := by
  let hq := onto_range (action K L Y E)
  exact LinearMap.congr_fun
    (congrArg Subtype.val ((LinearMap.liftOfSurjective hq).symm_apply_apply
      ⟨((M.normalized o).μ y).toLinearMap, M.kills o y⟩)) a

end HamiltonianAction
end NonlinearBKNMorphism.Coupling.Associated
