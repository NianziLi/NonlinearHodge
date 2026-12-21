import NonlinearBKNMorphism.Geometry.Correspondence.SheetGaugeTransition
import NonlinearBKNMorphism.Geometry.Correspondence.GaugePartsTransition
import NonlinearBKNMorphism.Geometry.Correspondence.ReductionCartan

/-!
# The horizontal lift of a compact reduction

We rotate the imaginary part of the logarithmic derivative into a
vertical tangent vector using the compact frame. Changes of frame
cancel by the adjoint transformation rule. This gives a splitting
of the tangent sequence without choosing a connection as input.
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

@[instance_reducible] private def gaugeLiftQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance gaugeLiftAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  gaugeLiftQuotient _

set_option maxHeartbeats 900000


variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]


namespace SheetGauge
variable {L form H E} (d : SheetGauge L form H E)
open FiberFrame

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℂ E] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]

    [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [CompactSpace (stabilizer L form)] [T2Space L.G.Points]
    [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

local notation "jK" => Subgroup.subtype (stabilizer L form)

variable (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)
    (hc : ∀ s : K.S.carrier, ∃ d : SheetGauge L form H E, s ∈ d.U)
    (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (stabilizer L form).subtype)
    (hi : Function.Injective (D Z E (stabilizer L form).subtype 1))
    (σ : CompactConjugation (LinearMap.range (D Z E (stabilizer L form).subtype 1).toLinearMap))


def displacement (x : X) : B →L[ℝ] A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (((d.frame ((bundleP).f x)).deriv (FrameAt.read d.frame x)
        (-(Complex.I • fundamental K₀ Z V (FrameAt.read d.frame x)
          (GaugeParts.ψAt B hi σ d.g ((bundleP).f x) a)))).val : A)
      map_add' := by
        intro a b
        simp only [map_add,smul_add,neg_add,Submodule.coe_add]
        rfl
      map_smul' := by
        intro c a
        simp only [map_smul,RingHom.id_apply,smul_comm Complex.I c,← smul_neg,Submodule.coe_smul]
        rfl }

omit [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [FiniteDimensional ℝ Z]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [T2Space L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier] in
theorem displacement_vertical (x : X) (a : B) :
    D A B (bundleP).f x (d.displacement hi σ x a) = 0 := by
  let s := (bundleP).f x
  let y := FrameAt.read d.frame x
  let v := -(Complex.I • fundamental K₀ Z V y (GaugeParts.ψAt B hi σ d.g s a))
  have hf := ((d.frame s).deriv y v).property
  have he : D A B (bundleP).f ((d.frame s).eval y) (d.displacement hi σ x a) = 0 := hf
  rw [show (d.frame s).eval y = x from FrameAt.eval_read d.frame x] at he
  exact he


variable (d' : SheetGauge L form H E)

omit [Nonempty L.Y.carrier] [TopologicalSpace (stabilizer L form)] [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [CompactSpace (stabilizer L form)]
    [T2Space L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] in
theorem eval_transition {s : S} (hs : s ∈ d.U) (hs' : s ∈ d'.U)
    {γ : K.PiOne} {k : K₀} (hp : branch d'.p s = γ • branch d.p s)
    (hg : d'.g s = L.ρ γ * d.g s * k.val) (y : Y) :
    (d'.frame s).eval y = (d.frame s).eval (k • y) := by
  rw [d'.eval_eq hs',d.eval_eq hs]
  symm
  apply (exact_classes L _ _ _ _).mpr
  refine ⟨γ,hp.symm,?_⟩
  change L.ρ γ • d.g s • (k.val • y) = d'.g s • y
  rw [hg,mul_smul,mul_smul]

omit [FiniteDimensional ℂ E] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [FiniteDimensional ℝ Z]
    [CompactSpace (stabilizer L form)] [T2Space L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] in
theorem deriv_transition {s : S} (k : K₀)
    (he : ∀ y : Y, (d'.frame s).eval y = (d.frame s).eval (k • y))
    (y : Y) (a : Z) :
    (show A from ((d'.frame s).deriv y
      (-(Complex.I • fundamental K₀ Z V y (adjoint Z k⁻¹ a)))).val) =
    (show A from ((d.frame s).deriv (k • y)
      (-(Complex.I • fundamental K₀ Z V (k • y) a))).val) := by
  let f := fun t : Y => k • t
  have hf : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) f y :=
    ((real_smooth (actionHol L k.val)) y).mdifferentiableAt (by simp)
  have hI (v : V) : D V V f y (Complex.I • v) = Complex.I • D V V f y v :=
    (Suspension.complex_iff y hf).mp (actionHol L k.val y) v
  have hd : D V A (d'.frame s).eval y =
      (D V A (d.frame s).eval (k • y)).comp (D V V f y) := by
    rw [show (d'.frame s).eval = (d.frame s).eval ∘ f from funext he]
    exact mfderiv_comp y (((d.frame s).smooth _).mdifferentiableAt (by simp)) hf
  have ha : D V V f y (fundamental K₀ Z V y (adjoint Z k⁻¹ a)) =
      fundamental K₀ Z V (k • y) a := by
    have hh := action_adjoint («V» := V) k y (adjoint Z k⁻¹ a)
    rw [← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply] at hh
    exact hh.symm
  rw [FrameAt.deriv_val,FrameAt.deriv_val,hd,ContinuousLinearMap.comp_apply,
    map_neg,hI,ha]


omit [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [FiniteDimensional ℝ Z]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [T2Space L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier] in
theorem displacement_at {s : S} (y : Y) (a : B) :
    d.displacement hi σ ((d.frame s).eval y) a =
      (show A from ((d.frame s).deriv y
        (-(Complex.I • fundamental K₀ Z V y (GaugeParts.ψAt B hi σ d.g s a)))).val) := by
  let F (t : S) (w : Y) : A := ((d.frame t).deriv w
    (-(Complex.I • fundamental K₀ Z V w (GaugeParts.ψAt B hi σ d.g t a)))).val
  exact congrArg₂ F ((d.frame s).projects y) (FrameAt.read_eval d.frame s y)

include eqv hj in
theorem displacement_change {s : S} (hs : s ∈ d.U) (hs' : s ∈ d'.U) (y : Y) (a : B) :
    d'.displacement hi σ ((d'.frame s).eval y) a = d.displacement hi σ ((d'.frame s).eval y) a := by
  obtain ⟨γ,k,hk,he⟩ := d.transition d' eqv hj hs hs'
  have hm := d.eval_transition d' hs hs' he.self_of_nhds.1 he.self_of_nhds.2
  have hψ := GaugeParts.ψAt_transition jK hj hi σ
    ((d.smooth s hs).mdifferentiableAt (by simp))
    ((d'.smooth s hs').mdifferentiableAt (by simp))
    (hk.mdifferentiableAt (by simp)) (c := L.ρ γ) (he.mono fun _ h => h.2) a
  refine Eq.trans ?_ (congrArg (fun x : X => d.displacement hi σ x a) (hm y).symm)
  rw [d'.displacement_at hi σ,d.displacement_at hi σ,hψ]
  exact d.deriv_transition d' (k s) hm y _

/-- Choose a chart at each point and add its vertical displacement. -/
def lift (x : X) : B →L[ℝ] A :=
  LinearMap.toContinuousLinearMap (show B →ₗ[ℝ] A from (realConnection L).lift x) + (hc ((bundleP).f x)).choose.displacement hi σ x

omit [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [FiniteDimensional ℝ Z]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [T2Space L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier] in
theorem lift_split (x : X) (a : B) :
    D A B (bundleP).f x (lift hc hi σ x a) = a := by
  rw [lift,add_apply,map_add,displacement_vertical,add_zero]
  exact (realConnection L).right x a

include eqv hj in
theorem lift_at {s : S} (hs : s ∈ d.U) (y : Y) (a : B) :
    lift hc hi σ ((d.frame s).eval y) a =
      (show A from (realConnection L).lift ((d.frame s).eval y) a) +
      (show A from ((d.frame s).deriv y
        (-(Complex.I • fundamental K₀ Z V y (GaugeParts.ψAt B hi σ d.g s a)))).val) := by
  let x := (d.frame s).eval y
  let g := (hc ((bundleP).f x)).choose
  have hg : s ∈ g.U := (show (bundleP).f x = s from (d.frame s).projects y) ▸
    (show (bundleP).f x ∈ g.U from (hc ((bundleP).f x)).choose_spec)
  exact congrArg (fun v : A => (show A from (realConnection L).lift x a) + v)
    ((g.displacement_change eqv hj hi σ d hg hs y a).symm.trans
      (d.displacement_at hi σ y a))

end SheetGauge
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
