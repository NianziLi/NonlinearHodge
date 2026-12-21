import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedClassificationOnSets
import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothChartPaths
import Mathlib.Topology.Algebra.MulAction

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
open MarkedGluing MarkedPoints

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

section Actions
variable {B : Type*} {Y : Type u} [TopologicalSpace B] [TopologicalSpace Y]
  {p : Y → B} [∀ b, ChartedSpace ℂ (Fiber p b)]
  {G : Type*} [Group G] [MulAction G B] [MulAction G Y] [ContinuousConstSMul G Y]
  {b₀ : B}

/-- The action induced on the central fiber of an equivariant family. -/
def central (over : ∀ a : G, ∀ y, p (a • y) = a • p y)
    (fix : ∀ a : G, a • b₀ = b₀) (a : G) : Fiber p b₀ ≃ₜ Fiber p b₀ :=
  (Homeomorph.smul a).subtype (fun y => by
    change p y = b₀ ↔ p (a • y) = b₀
    rw [over]
    exact ⟨fun h => (congrArg (a • ·) h).trans (fix a),
      fun h => smul_left_cancel a (h.trans (fix a).symm)⟩)

/-- The unmarked orbit hypothesis. The underlying group acts on the
family, is faithful on the central fiber, and all fiber biholomorphisms
come from this action. No assertion about marked points is included. -/
structure OrbitData (p : Y → B) [∀ b, ChartedSpace ℂ (Fiber p b)] (G : Type*)
    [Group G] [MulAction G B] [MulAction G Y] [ContinuousConstSMul G Y] (b₀ : B) : Prop where
  over : ∀ a : G, ∀ y, p (a • y) = a • p y
  fix : ∀ a : G, a • b₀ = b₀
  hol : ∀ a : G, HolomorphicMap (central over fix a)
  faithful : ∀ a : G, (∀ y : Fiber p b₀, a • y.val = y.val) → a = 1
  orbit : ∀ b c : B, ∀ f : Fiber p b ≃ₜ Fiber p c,
    HolomorphicMap f → HolomorphicMap f.symm →
      ∃ a : G, a • b = c ∧ ∀ y, (f y).val = a • y.val

/-- Moving the parameter along a path transports the comparison of
markings to the central fiber as a homotopy. -/
theorem centerHomotopy [PathConnectedSpace B] (m : ∀ b, S ≃ₜ Fiber p b)
    (hc : Continuous (fun z : B × S => (m z.1 z.2).val))
    (ρ : Y → S) (hρ : Continuous ρ) (hi : ∀ b s, ρ (m b s).val = s)
    (orb : OrbitData p G b₀) (a : G) (b c : B)
    (f : Fiber p b ≃ₜ Fiber p c) (ha : ∀ y, (f y).val = a • y.val)
    (hf : MarkedMaps.Respects o (m b) (m c) f) :
    ContinuousMap.Homotopic
      (⟨fun s => central orb.over orb.fix a (m b₀ s),
        (central orb.over orb.fix a).continuous.comp (m b₀).continuous⟩ : C(S,Fiber p b₀))
      (⟨m b₀,(m b₀).continuous⟩ : C(S,Fiber p b₀)) := by
  obtain ⟨r,hr,he⟩ := hf
  let γ := PathConnectedSpace.somePath b₀ b
  let H : I × S → S := fun z => ρ (a • (m (γ z.1) z.2).val)
  have hH : Continuous H :=
    hρ.comp ((continuous_const_smul a).comp
      (hc.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)))
  let k : C(S,S) := ⟨fun s => ρ (a • (m b₀ s).val),
    hρ.comp ((continuous_const_smul a).comp (hc.comp (continuous_const.prodMk continuous_id)))⟩
  have hk : ContinuousMap.Homotopic k (MarkedMaps.map r) := by
    refine ⟨⟨⟨H,hH⟩,?_,?_⟩⟩
    · intro s
      change ρ (a • (m (γ 0) s).val) = _
      rw [γ.source]
      rfl
    · intro s
      change ρ (a • (m (γ 1) s).val) = r.e s
      rw [γ.target,← ha,he,hi]
  let N : C(S,Fiber p b₀) := ⟨m b₀,(m b₀).continuous⟩
  have H' := (ContinuousMap.Homotopic.refl N).comp
    (hk.trans (MarkedMaps.homotopicOfClass hr))
  have ee : N.comp k = (⟨fun s => central orb.over orb.fix a (m b₀ s),
      (central orb.over orb.fix a).continuous.comp (m b₀).continuous⟩ : C(S,Fiber p b₀)) := by
    ext s
    let y := central orb.over orb.fix a (m b₀ s)
    change (m b₀ (ρ y.val)).val = y.val
    obtain ⟨t,ht⟩ := (m b₀).surjective y
    rw [← ht,hi]
  rw [ee] at H'
  exact H'

/-- Injectivity of the marked patch from equivariance and rigidity of
the central fiber. The orbit hypothesis concerns unmarked curves. -/
theorem injective [PathConnectedSpace B] [CompactSpace S] [T2Space S]
    {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hx : ∀ b, ComplexAtlas (Fiber p b)) (m : ∀ b, S ≃ₜ Fiber p b)
    (hc : Continuous (fun z : B × S => (m z.1 z.2).val))
    (ρ : Y → S) (hρ : Continuous ρ) (hi : ∀ b s, ρ (m b s).val = s)
    (orb : OrbitData p G b₀) : Function.Injective (classifier o hx m) := by
  intro b c he
  obtain ⟨f⟩ := class_eq.mp he
  obtain ⟨a,ha,hf⟩ := orb.orbit b c f.e f.hol f.inv
  have ht := centerHomotopy m hc ρ hρ hi orb a b c f.e hf f.marked
  let _ := (m b₀).t2Space
  let _ := (m b₀).compactSpace
  have eq := markedRigidityOfSurfaceGenus (hx b₀) hg h2 (m b₀) (m b₀)
    (central orb.over orb.fix a) (Homeomorph.refl _) (orb.hol a) (MarkedMaps.hol_refl _)
    ht (ContinuousMap.Homotopic.refl _)
  have one : a = 1 := by
    apply orb.faithful
    intro y
    change (central orb.over orb.fix a y).val = y.val
    rw [eq]
    rfl
  rw [one,one_smul] at ha
  exact ha

end Actions
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
end
