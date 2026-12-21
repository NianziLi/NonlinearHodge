import NonlinearBKNMorphism.Geometry.Correspondence.MatrixGauge
import NonlinearBKNMorphism.Geometry.Correspondence.SheetHolomorphic

/-!
# The harmonic map equation before forming the suspension

A local representative g of the map into the homogeneous space
gives the coefficient Ad(g)(σ(g⁻¹dg) - g⁻¹dg)/2 in the flat frame.
We identify it with the coefficient of the induced connection on
the associated space. This transports the principal equations using
only germs of maps into the universal cover.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace MatrixMetric
open ReductiveGroup Global Hamiltonian Filter
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction

variable {L} (m : MatrixMetric L)

attribute [local instance] cosetAction

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "E" => ambient L
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)

open PrincipalEquations GeometricData Axes

local notation "X" => CoverAtlas.Space (atlas K) L

/-- The real connection form read directly from a matrix-valued map. -/
def coefficient (g : B → G) (s : B) : B →ₗ[ℝ] E :=
  (2 : ℝ)⁻¹ • (adjoint E (g s)).toLinearMap.comp
    ((m.conjugation.realLinear - LinearMap.id).comp (GaugeParts.form E g s).toLinearMap)

theorem coefficient_apply (g : B → G) (s a : B) :
    m.coefficient g s a = (2 : ℝ)⁻¹ • dualForm m.conjugation.realLinear g s a := rfl

/-- The vanishing bracket and real line trace in the flat gauge. -/
def Equations (g : B → G) (s : B) : Prop :=
  let α := m.coefficient g
  (∀ a b, commutator G (higgs α a s) (higgs α b s) = 0) ∧
  (∀ a, fderiv ℝ (fun t => α t a) s a +
    fderiv ℝ (fun t => α t (Complex.I • a)) s (Complex.I • a) = 0)

namespace SmoothReduction
variable {m} (r : m.SmoothReduction) [Nonempty L.Y.carrier]

theorem coefficient_eq (x : X) (s : B) (hs : (s,(0 : V)) ∈ domain L x)
    (g : B → G) (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g s)
    (hr : ∀ᶠ t in 𝓝 s, g t • m.form = HarmonicReduction.family m.form r.orbit (slicePath L x t)) :
    m.coefficient g s = r.data.flatForm m.kahler r.charts r.cartan x s («E» := E) := by
  let _ := MatrixModel.complexLie.{u} L.G
  let _ := MatrixModel.realLie.{u} L.G
  let _ := smoothGroupAction L (MatrixModel.coordinates.{u} L.G)
  have hi := m.inclusion.mdifferentiable (by simp) 1
  have horb := inverseOrbitHol L (MatrixModel.coordinates.{u} L.G)
  ext a
  have hp := r.cartan.principal _ _ _
  have ht := r.data.tangent_of_principal m.kahler r.charts hp x g s a hs hg hr
  obtain ⟨k,hk⟩ := r.data.tangent_formula m.kahler r.charts r.cartan hi horb x g s a hs hg ht
  have he := r.data.cartan_formula m.kahler r.charts r.cartan hi horb m.conjugation
    x s a g hr.self_of_nhds k hk
  rw [coefficient_apply,← he,two_smul,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem harmonic_of_gauges (h : ∀ (x : X) (s : B), (s,(0 : V)) ∈ domain L x →
    ∃ g : B → G, m.Equations g s ∧ ∀ᶠ t in 𝓝 s,
      MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t ∧ QuotientGroup.mk (g t) = r.orbit (slicePath L x t)) :
    r.Harmonic := by
  intro x s hs
  have hm : (s,(0 : V)) ∈ domain L x :=
    ⟨hs,Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩
  obtain ⟨g,hg,hu⟩ := h x s hm
  let α := r.data.flatForm m.kahler r.charts r.cartan x («E» := E)
  have he : m.coefficient g =ᶠ[𝓝 s] α := by
    have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
    filter_upwards [ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem hm),
      hu.eventually_nhds] with t ht hh
    apply r.coefficient_eq x t ht g hh.self_of_nhds.1
    filter_upwards [hh] with b hb
    unfold HarmonicReduction.family
    rw [← hb.2]
    rfl
  have hd (a : B) :
      fderiv ℝ (fun t => α t a) s = fderiv ℝ (fun t => m.coefficient g t a) s :=
    (show (fun t => α t a) =ᶠ[𝓝 s] fun t => m.coefficient g t a from
      he.symm.mono fun _ h => DFunLike.congr_fun h a).fderiv_eq
  constructor
  · intro a b
    have hi (a : B) : higgs α a s = higgs (m.coefficient g) a s := by
      unfold higgs
      rw [he.eq_of_nhds]
    change commutator G (higgs α a s) (higgs α b s) = 0
    rw [hi,hi]
    exact hg.1 a b
  · intro a
    change fderiv ℝ (fun t => α t a) s a +
      fderiv ℝ (fun t => α t (Complex.I • a)) s (Complex.I • a) = 0
    rw [hd,hd]
    exact hg.2 a

end SmoothReduction

/-- A smooth equivariant map to the homogeneous space, satisfying
the principal equations on holomorphic germs upstairs. The local
lift is allowed to vary from point to point. -/
structure PrincipalMetric where
  orbit : PathCover K → G ⧸ m.group
  equivariant : ∀ γ : K.PiOne, ∀ p : PathCover K, orbit (γ • p) = L.ρ γ • orbit p
  localLift : ∀ p : PathCover K, ∃ g : PathCover K → G,
    (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g q ∧ QuotientGroup.mk (g q) = orbit q) ∧
    ∀ (f : B → PathCover K) (s : B), f s = p →
      (∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) f t) → m.Equations (g ∘ f) s

namespace PrincipalMetric
variable {m} (r : m.PrincipalMetric)
    (act : HamiltonianAction m.group m.algebra L.Y.carrier L.Y.model)
    (model : ∀ y v w, act.form y v w = (m.form.eval (y,v,w)).im)

def associated : m.SmoothReduction where
  orbit := r.orbit
  equivariant := r.equivariant
  smooth p := ⟨(r.localLift p).choose,(r.localLift p).choose_spec.1⟩
  action := act
  model := model

variable [Nonempty L.Y.carrier]

theorem harmonic : (r.associated act model).Harmonic := by
  apply (r.associated act model).harmonic_of_gauges
  intro x s hs
  obtain ⟨g,hg,he⟩ := r.localLift (slicePath L x s)
  have hd : ∀ᶠ t in 𝓝 s, (t,(0 : V)) ∈ domain L x := by
    have ho : Continuous (fun t : B => (t,(0 : V))) := continuous_id.prodMk continuous_const
    exact ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem hs)
  refine ⟨g ∘ slicePath L x,he _ s rfl (hd.mono fun _ h => slicePath_holomorphic L x h),?_⟩
  filter_upwards [hd,(slicePath_smooth L x hs).continuousAt.eventually hg] with t ht hu
  exact ⟨(hu.1.comp t (slicePath_smooth L x ht)).mdifferentiableAt (by simp),hu.2⟩

/-- The only remaining geometric datum besides the principal metric
is the Hamiltonian action on the model fibre. -/
def splitting : Splitting.{u,u} L :=
  (r.associated act model).splitting (r.harmonic act model)

end PrincipalMetric

theorem equations_const (g : G) (s : B) : m.Equations (fun _ => g) s := by
  let α := m.coefficient (fun _ => g)
  have hz (t a : B) : α t a = 0 := by
    change m.coefficient _ t a = 0
    rw [coefficient_apply]
    have hzero : gaugeForm E (fun _ : B => g) t a = 0 := by
      change D E E (fun v : G => g⁻¹ * v) g (D B E (fun _ : B => g) t a) = 0
      unfold D
      rw [mfderiv_const]
      exact map_zero _
    simp only [dualForm,hzero,map_zero,sub_zero,smul_zero]
  have hh (a : B) : higgs α a s = 0 := by
    change -((2 : ℝ)⁻¹ • (α s a - Complex.I • α s (Complex.I • a))) = 0
    rw [hz,hz,smul_zero,sub_zero,smul_zero,neg_zero]
  constructor
  · intro a b
    change commutator G (higgs α a s) (higgs α b s) = 0
    rw [hh,Associated.commutator]
    exact map_zero (D E E (fun k : G => adjoint E k (higgs α b s)) 1)
  · intro a
    change fderiv ℝ (fun t => α t a) s a +
      fderiv ℝ (fun t => α t (Complex.I • a)) s (Complex.I • a) = 0
    simp [hz]

/-- A conjugate of the monodromy lies in the compact subgroup.
In this case the principal metric is constant in the corresponding frame. -/
def constantMetric (g : G) (h : ∀ γ : K.PiOne, g⁻¹ * L.ρ γ * g ∈ m.group) :
    m.PrincipalMetric where
  orbit _ := QuotientGroup.mk g
  equivariant γ _ := by
    change QuotientGroup.mk g = QuotientGroup.mk (L.ρ γ * g)
    exact QuotientGroup.eq.mpr (by rw [← mul_assoc]; exact h γ)
  localLift _ := ⟨fun _ => g,Eventually.of_forall fun _ => ⟨contMDiffAt_const,rfl⟩,
    fun _ s _ _ => m.equations_const g s⟩

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
