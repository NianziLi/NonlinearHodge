import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCharacterDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamTransition

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s t : S}
    {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : W → W →L[ℝ] W} {J : V → V →L[ℝ] V}

open NonlinearHodge.PaperGeometry

variable {U : ComplexManifold} {D : HiggsMorphisms.Object U}
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {k : CharacterChart D P W} {l : CharacterChart D Q V}
    (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (a : ↥(N.domain ∩ M.domain))
    (B : FiberFrame L A s k.fiberA) (C : FiberFrame L A t l.fiberA)

/-- Both rates are ordinary coordinate derivatives of the same actual
family of de Rham classes. Only the base curve must be continuous.
Only the coordinate velocities at the center appear. -/
def CommonRates (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (a : ↥(N.domain ∩ M.domain))
    (B : FiberFrame L A s k.fiberA) (C : FiberFrame L A t l.fiberA) : Prop :=
  ∀ v : D.total.model,
    ∃ (b : ℝ → ↥(N.domain ∩ M.domain)) (p : ℝ → W) (q : ℝ → V),
      Tendsto b (𝓝 0) (𝓝 a) ∧ p 0 = 0 ∧ q 0 = 0 ∧
      HasDerivAt p (k.rate v) 0 ∧ HasDerivAt q (l.rate v) 0 ∧
      ∀ᶠ r in 𝓝 0, ∃ y : FiberSpace L (curveCoordinates A) (b r).val,
        B.point (p r) = fiberCoordinate N L ⟨(b r).val,(b r).property.1⟩ y ∧
        C.point (q r) = fiberCoordinate M L ⟨(b r).val,(b r).property.2⟩ y

/-- Read the same energy function on the actual central de Rham fiber
in a single marking. -/
def ReadsEnergy (N : MarkedNeighborhood A s) (r : ↥N.domain)
    (B : FiberFrame L A s k.fiberA)
    (E : FiberSpace L (curveCoordinates A) r.val → ℝ) : Prop :=
  ∀ᶠ w in 𝓝 0, k.energy (0,w) = E ((fiberCoordinate N L r).symm (B.point w))

theorem common_rates_change
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hr : CommonRates (k := k) (l := l) N M a B C)
    (E : FiberSpace L (curveCoordinates A) a.val → ℝ)
    (he : ReadsEnergy (k := k) N ⟨a.val,a.property.1⟩ B E)
    (he' : ReadsEnergy (k := l) M ⟨a.val,a.property.2⟩ C E) :
    Nonempty (k.Change l) := by
  have test (v : D.total.model) :
      ∃ (p : ℝ → W) (q : ℝ → V), p 0 = 0 ∧ q 0 = 0 ∧
        HasDerivAt p (k.rate v) 0 ∧ HasDerivAt q (l.rate v) 0 ∧
        ∀ᶠ r in 𝓝 0, C.point (q r) = fiberChange N M L a (B.point (p r)) := by
    obtain ⟨b,p,q,tb,hp,hq,dp,dq,hy⟩ := hr v
    refine ⟨p,q,hp,hq,dp,dq,?_⟩
    filter_upwards [hy,tb.eventually (overlap_change N M L genus a)] with r h hz
    obtain ⟨y,h₁,h₂⟩ := h
    rw [h₁,h₂,hz y]
  have h₀ : fiberChange N M L a (B.point 0) = C.point 0 := by
    obtain ⟨p,q,hp,hq,_,_,h⟩ := test 0
    simpa only [hp,hq] using h.self_of_nhds.symm
  obtain ⟨g,hg,dg,hI,gp⟩ := B.transition C N M a h₀
  have tg : Tendsto g (𝓝 0) (𝓝 0) := hg ▸ dg.continuousAt.tendsto
  refine ⟨g,hg,dg,?_,hI,?_⟩
  · intro v
    obtain ⟨p,q,hp,hq,dp,dq,h⟩ := test v
    have tp : Tendsto p (𝓝 0) (𝓝 0) := hp ▸ dp.continuousAt.tendsto
    have tq : Tendsto q (𝓝 0) (𝓝 0) := hq ▸ dq.continuousAt.tendsto
    obtain ⟨Z,hZ,inj⟩ := C.locally_injective
    have eq : g ∘ p =ᶠ[𝓝 0] q := by
      filter_upwards [h,tp.eventually gp,tq.eventually_mem hZ,
        (tg.comp tp).eventually_mem hZ] with r hr hg' h₁ h₂
      exact inj h₂ h₁ (hg'.trans hr.symm)
    have d : HasFDerivAt g (fderiv ℝ g 0) (p 0) := by
      rw [hp]
      exact (dg.differentiableAt (by norm_num)).hasFDerivAt
    exact (dq.congr_of_eventuallyEq eq).unique (d.comp_hasDerivAt _ dp)
  · filter_upwards [he,tg.eventually he',gp] with w hw hw' hgw
    rw [hw,hw',hgw]
    exact congrArg E ((fiberCoordinate M L ⟨a.val,a.property.2⟩).symm_apply_apply _).symm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end