import NonlinearBKNMorphism.Geometry.Correspondence.MatrixHolomorphic

/-!
# The action preserves the components of the fiber

The group in Definition 5.20 is connected in the topology of its affine
matrix coordinates. Local logarithms turn continuity in those coordinates
into continuity of the action on the original complex manifold.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520

open NonlinearHodge.PaperGeometry Filter Set
open scoped Manifold Topology ContDiff

universe u

namespace ReductiveGroup

variable (G : ReductiveGroup)

/-- Locally, every continuous family of matrices in the group has a
continuous lift through a single translated exponential parameter. -/
theorem local_parameter {X : Type*} [TopologicalSpace X] (p : X → G.Points)
    {x : X} (hp : ContinuousAt (G.coord ∘ p) x) :
    ∃ v : X → G.Lie, ContinuousAt v x ∧ (G.param (p x) ∘ v) =ᶠ[𝓝 x] p := by
  obtain ⟨c⟩ := G.ambientLaw.exists_log
  let g := p x
  let z := G.ambientMul (G.coord g⁻¹) ∘ (G.coord ∘ p)
  have hz : ContinuousAt z x := (G.ambientMul (G.coord g⁻¹)).continuous.continuousAt.comp hp
  have he (y : X) : z y = G.coord (g⁻¹ * p y) := G.ambientMul_coord _ _
  have h₀ : z x = G.ambientLaw.e := by
    change z x = G.coord 1
    rw [he,show p x = g from rfl,inv_mul_cancel]
  have hd : ContinuousAt c.log (z x) := h₀.symm ▸ c.diff.continuousAt
  have hr : ∀ᶠ w in 𝓝 (z x), w ∈ G.ambientLaw.S → G.ambientLaw.exponential (c.log w) = w :=
    h₀.symm ▸ c.right
  refine ⟨c.log ∘ z,hd.comp hz,?_⟩
  filter_upwards [hz.eventually hr] with y hy
  apply G.coord_injective
  refine (G.coord_param g (c.log (z y))).trans ?_
  change G.ambientMul (G.coord g) (G.ambientLaw.exponential (c.log (z y))) = G.coord (p y)
  rw [hy ⟨_,(he y).symm⟩,he,G.ambientMul_coord,mul_inv_cancel_left]

end ReductiveGroup

namespace ReductiveOfKahlerType

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)

/-- Joint holomorphy tested in arbitrary finite-dimensional complex
parameters, without requiring a choice of basis in the statement. -/
theorem act_on_parameters {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {p : E → L.G.Points} {y : E → L.Y.carrier}
    (hp : DifferentiableOn ℂ (L.G.coord ∘ p) U)
    (hy : MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,L.Y.model) y U) :
    MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,L.Y.model) (fun z => L.act (p z) (y z)) U := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let V := e.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage e.symm.continuous
  have he : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,_) e :=
    mdifferentiable_iff_differentiable.mpr e.differentiable
  have hi : MDifferentiable 𝓘(ℂ,_) 𝓘(ℂ,E) e.symm :=
    mdifferentiable_iff_differentiable.mpr e.symm.differentiable
  have hm : MapsTo e.symm V U := fun _ h => h
  have hn : MapsTo e U V := fun x h => show e.symm (e x) ∈ U by simpa using h
  have h := L.holomorphic _ V hV (p ∘ e.symm) (y ∘ e.symm)
    (hp.comp e.symm.differentiable.differentiableOn hm) (hy.comp hi.mdifferentiableOn hm)
  simpa only [act,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply]
    using h.comp he.mdifferentiableOn hn

/-- Orbit maps are holomorphic in the translated Lie algebra parameters. -/
theorem orbit_param_holomorphic (g : L.G.Points) (y : L.Y.carrier) :
    MDifferentiable 𝓘(ℂ,L.G.Lie) 𝓘(ℂ,L.Y.model) (fun v => L.act (L.G.param g v) y) :=
  mdifferentiableOn_univ.mp (L.act_on_parameters isOpen_univ
    (L.G.param_diff g).differentiableOn mdifferentiableOn_const)

theorem orbit_param_zero (g : L.G.Points) (y : L.Y.carrier) :
    L.act (L.G.param g 0) y = L.act g y :=
  congrArg (fun z => L.act z y) (L.G.coord_injective
    ((L.G.coord_param g 0).trans (L.G.ambientLaw.chart_zero _)))

theorem continuous_orbit_of_coord {X : Type*} [TopologicalSpace X]
    (p : X → L.G.Points) (hp : Continuous (L.G.coord ∘ p)) (y : L.Y.carrier) :
    Continuous (fun x => L.act (p x) y) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨v,hv,he⟩ := L.G.local_parameter p (x := x) hp.continuousAt
  apply ((L.orbit_param_holomorphic (p x) y).continuous.continuousAt.comp hv).congr_of_eventuallyEq
  exact he.symm.mono fun _ h => congrArg (fun g => L.act g y) h

/-- The orbit map on the affine realization used by `L.connected`. -/
def orbitMap (y : L.Y.carrier) (x : range L.G.coord) := L.act x.property.choose y

theorem orbit_coord (y : L.Y.carrier) (g : L.G.Points) :
    L.orbitMap y ⟨L.G.coord g,mem_range_self g⟩ = L.act g y := by
  exact congrArg (fun z => L.act z y) (L.G.coord_injective
    (show L.G.coord g ∈ range L.G.coord from mem_range_self g).choose_spec)

theorem orbit_continuous (y : L.Y.carrier) : Continuous (L.orbitMap y) := by
  let p (x : range L.G.coord) := x.property.choose
  have he : L.G.coord ∘ p = Subtype.val := funext fun x => x.property.choose_spec
  exact L.continuous_orbit_of_coord p (by rw [he]; exact continuous_subtype_val) y

theorem act_mem_connectedComponent (g : L.G.Points) (y : L.Y.carrier) :
    L.act g y ∈ connectedComponent y := by
  let _ : ConnectedSpace (range L.G.coord) := isConnected_iff_connectedSpace.mp L.connected
  have h₀ : y ∈ range (L.orbitMap y) := by
    refine ⟨⟨L.G.coord 1,mem_range_self 1⟩,?_⟩
    rw [L.orbit_coord,act,map_one]
    rfl
  exact (isPreconnected_range (L.orbit_continuous y)).subset_connectedComponent h₀
    ⟨⟨L.G.coord g,mem_range_self g⟩,L.orbit_coord y g⟩

theorem connectedComponent_act (g : L.G.Points) (y : L.Y.carrier) :
    connectedComponent (L.act g y) = connectedComponent y :=
  (connectedComponent_eq (L.act_mem_connectedComponent g y)).symm

end ReductiveOfKahlerType

end NzLean.NonlinearHarmonicMetrics.Definition520
