import NonlinearBKNMorphism.Geometry.Correspondence.ReductionCartan
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothFrameLifts

/-!
# Recovering a compact moment map from individual Hamiltonians

A Hamiltonian for a single direction is determined only up to an
additive constant. Subtracting its mean on one compact orbit makes
it unique, forces additivity and homogeneity, and gives equivariance
by translation invariance of Haar measure. Finite-dimensionality
then upgrades smoothness of the individual functions to smoothness
of the moment map with values in the dual Lie algebra.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated.OrbitMoment

open MeasureTheory Filter Set Global
open scoped Manifold Topology ContDiff
open Graphs.Suspension.PathCover

variable {K Z Y V : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z K]
    [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V Y] [MulAction K Y]
    [IsManifold 𝓘(ℝ,V) 1 Y] [PreconnectedSpace Y]

local notation "IY" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 900000


omit [IsManifold 𝓘(ℝ,V) 1 Y] [PreconnectedSpace Y] in
theorem dual_smooth [FiniteDimensional ℝ Z] (μ : Y → Z →L[ℝ] ℝ)
    (h : ∀ a, ContMDiff IY IR ∞ (fun y => μ y a)) :
    ContMDiff IY 𝓘(ℝ,Z →L[ℝ] ℝ) ∞ μ := by
  let T : (Z →L[ℝ] ℝ) →ₗ[ℝ] (Z → ℝ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  intro y
  obtain ⟨a,ha,he⟩ := SmoothFrameLifts.exists_lift T (fun t => T (μ t)) y
    (Eventually.of_forall fun t => ⟨μ t,rfl⟩) (fun z => h z y)
  exact ha.congr_of_eventuallyEq (he.mono fun _ hh =>
    ContinuousLinearMap.ext fun z => congrFun hh z)


theorem subtract_constant {f g : Y → ℝ} (hf : ContMDiff IY IR ∞ f)
    (hg : ContMDiff IY IR ∞ g) (hd : ∀ y v, D V ℝ f y v = D V ℝ g y v)
    (y z : Y) : f y - g y = f z - g z := by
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
  exact Complex.ofReal_injective (h.apply_eq_of_preconnectedSpace y z)

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] [ContinuousSMul K Y] (o : Y)

def center (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MulAction K Y]
    (o : Y) (f : Y → ℝ) (y : Y) : ℝ :=
  f y - ⨍ k : K, f (k • o) ∂Measure.haar

omit [IsManifold 𝓘(ℝ,V) 1 Y] [PreconnectedSpace Y] in
theorem orbit_integrable {f : Y → ℝ} (hf : ContMDiff IY IR ∞ f) :
    Integrable (fun k : K => f (k • o)) Measure.haar :=
  (hf.continuous.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem center_unique {f g : Y → ℝ} (hf : ContMDiff IY IR ∞ f)
    (hg : ContMDiff IY IR ∞ g) (hd : ∀ y v, D V ℝ f y v = D V ℝ g y v)
    (y : Y) : center K o f y = center K o g y := by
  have he : (fun k : K => f (k • o)) - (fun k : K => g (k • o)) = fun _ => f y - g y :=
    funext fun k => subtract_constant hf hg hd _ y
  have h : (⨍ k : K, f (k • o) ∂Measure.haar) - (⨍ k : K, g (k • o) ∂Measure.haar) =
      f y - g y := by
    rw [← average_sub (orbit_integrable o hf) (orbit_integrable o hg),he,average_const]
  unfold center
  linarith


omit [IsManifold 𝓘(ℝ,V) 1 Y] [PreconnectedSpace Y] in
theorem center_add {f g : Y → ℝ} (hf : ContMDiff IY IR ∞ f) (hg : ContMDiff IY IR ∞ g)
    (y : Y) : center K o (fun t => f t + g t) y = center K o f y + center K o g y := by
  unfold center
  have h : (⨍ k : K, f (k • o) + g (k • o) ∂Measure.haar) =
      (⨍ k : K, f (k • o) ∂Measure.haar) + (⨍ k : K, g (k • o) ∂Measure.haar) :=
    average_add (orbit_integrable (K := K) o hf) (orbit_integrable (K := K) o hg)
  rw [h]
  exact (sub_add_sub_comm _ _ _ _).symm

omit [TopologicalSpace Y] [PreconnectedSpace Y] [ContinuousSMul K Y] in
theorem center_smul (f : Y → ℝ) (c : ℝ) (y : Y) :
    center K o (fun t => c • f t) y = c • center K o f y := by
  simp only [center,average_const_smul,smul_sub]

omit [TopologicalSpace Y] [PreconnectedSpace Y] [ContinuousSMul K Y] in
theorem center_translate (f : Y → ℝ) (k : K) (y : Y) :
    center K o (fun t => f (k • t)) y = center K o f (k • y) := by
  unfold center
  rw [average_eq,average_eq,
    ← integral_mul_left_eq_self (μ := Measure.haar) (fun l : K => f (l • o)) k]
  simp only [mul_smul]

variable [LieGroup 𝓘(ℝ,Z) ∞ K] [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ K Y]
    [FiniteDimensional ℝ Z]

/-- Exactness for each infinitesimal action suffices on a connected
fibre. There is no compactness assumption on the fibre. -/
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
    { toFun := fun a => center K o (f a) y
      map_add' := by
        intro a b
        refine Eq.trans ?_ (center_add o (smooth a) (smooth b) y)
        refine center_unique o (smooth _) ((smooth _).add (smooth _)) ?_ y
        intro z v
        have he : D V ℝ (f a + f b) z v = D V ℝ (f a) z v + D V ℝ (f b) z v :=
          DFunLike.congr_fun (mfderiv_add (hd a z) (hd b z)) v
        rw [he,deriv,deriv,deriv,map_add,map_add,LinearMap.add_apply,neg_add]
      map_smul' := by
        intro c a
        refine Eq.trans ?_ (center_smul o (f a) c y)
        let l := c • ContinuousLinearMap.id ℝ ℝ
        have hl : ContMDiff IR IR ∞ l := l.contDiff.contMDiff
        refine center_unique o (smooth (c • a)) (hl.comp (smooth a)) ?_ y
        intro z v
        have he : D V ℝ (l ∘ f a) z v = c • D V ℝ (f a) z v := by
          have he' := mfderiv_comp z (l.differentiable.mdifferentiable (f a z)) (hd a z)
          rw [mfderiv_eq_fderiv,l.hasFDerivAt.fderiv] at he'
          exact DFunLike.congr_fun he' v
        rw [he,deriv,deriv,map_smul,map_smul,LinearMap.smul_apply,smul_neg] }
  have hs (a : Z) : ContMDiff IY IR ∞ (fun t => μ t a) :=
    (smooth a).sub contMDiff_const
  refine ⟨form,sk,μ,dual_smooth μ hs,?_,?_⟩
  · intro k y a
    refine Eq.trans (center_translate o (f (adjoint Z k a)) k y).symm ?_
    let g := fun z : Y => k • z
    have hg : ContMDiff IY IY ∞ g :=
      (show ContMDiff IY 𝓘(ℝ,Z) ∞ (fun _ : Y => k) from contMDiff_const).smul contMDiff_id
    refine center_unique o ((smooth _).comp hg) (smooth _) ?_ y
    intro z v
    have he := mfderiv_comp z (hd (adjoint Z k a) (g z)) (hg.mdifferentiable (by simp) z)
    refine (DFunLike.congr_fun he v).trans ?_
    change D V ℝ (f (adjoint Z k a)) (k • z) (D V V g z v) = D V ℝ (f a) z v
    unfold g
    rw [deriv,deriv,action_adjoint,inv]
  · intro y a v
    have hf := mfderiv_sub (hd a y)
      (mdifferentiableAt_const (c := ⨍ k : K, f a (k • o) ∂Measure.haar))
    erw [mfderiv_const,sub_zero] at hf
    exact (DFunLike.congr_fun hf v).trans (deriv a y v)

end NonlinearBKNMorphism.Coupling.Associated.OrbitMoment
