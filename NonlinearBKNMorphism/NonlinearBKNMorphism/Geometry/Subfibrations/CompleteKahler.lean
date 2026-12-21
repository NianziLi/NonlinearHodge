import NonlinearBKNMorphism.Geometry.Subfibrations.BranchedKahler
import NonlinearBKNMorphism.Geometry.Subfibrations.HermitianCompleteness
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Complete Kähler metrics for locally semi-finite projections

Li–Sheng, Lemma 5.3 (`lem:Sigma_kahler_k0`). The construction allows
ramification, disconnected sources and infinitely many sheets. In the
connected case completeness agrees with completeness of the ordinary
Riemannian distance by `Hermitian.complete_iff`.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations

theorem LocallySemiFinite.properOnComponents {S T : Type*}
    [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
    (hf : LocallySemiFinite p) : ProperOnComponents p := by
  intro s
  obtain ⟨U,hU,hs,hc⟩ := hf s
  refine ⟨U,hU.mem_nhds hs,fun x hx => ?_⟩
  exact (hc ⟨connectedComponentIn (p ⁻¹' U) x,x,hx,rfl⟩).1

variable {B D S T : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ D]
    [TopologicalSpace S] [ChartedSpace B S] [T2Space S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace T] [ChartedSpace D T] [T2Space T] [IsManifold 𝓘(ℂ,D) 1 T]

/-- Completeness is measured by the intrinsic length metric of the given form. -/
def IsCompleteKahler (Ω : TwoForm B S) : Prop :=
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  letI := ChartedSpace.locallyCompactSpace B S
  letI := complexAtlasSmooth B S
  letI := realAtlasOfComplex B S
  ClosedTwo Ω ∧ ∃ h : Hermitian (complexJ B S) Ω, h.Complete (continuous_complexJ B S)

/-- The Kähler form can be chosen to dominate the pullback even at
critical points. Only holomorphicity and local semi-finiteness of the
projection are used. -/
theorem complete_kahler_of_locallySemiFinite [SigmaCompactSpace S]
    {p : T → S} (hp : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
    (hf : LocallySemiFinite p) {Ω : TwoForm B S} (hΩ : IsCompleteKahler Ω) :
    ∃ Z : TwoForm D T, IsCompleteKahler Z ∧
      ∀ z, diagonal (complexJ D T) (pullTwo D p Ω) z ≤ diagonal (complexJ D T) Z z := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  have : FiniteDimensional ℝ D := FiniteDimensional.trans ℝ ℂ D
  have := ChartedSpace.locallyCompactSpace B S
  have := ChartedSpace.locallyCompactSpace D T
  have := complexAtlasSmooth B S
  have := complexAtlasSmooth D T
  have := realAtlasOfComplex B S
  have := realAtlasOfComplex D T
  have h := holomorphic_smooth hp
  have r := smooth_of_complex h
  obtain ⟨closed, b, complete⟩ := hΩ
  obtain ⟨Z, g, hz, dom⟩ :=
    dominating_kahler hf h r b closed (continuous_diagonal_of_smooth b.1)
  exact ⟨Z, ⟨hz, g, g.complete_of_pullback (continuous_complexJ D T) b
    (continuous_complexJ B S) r (pseudoHolomorphic_of_smooth h r)
    hf.properOnComponents dom complete⟩, dom⟩

/-- If the projection is unramified, its pullback already works. -/
theorem complete_kahler_unramified
    {p : T → S} (hp : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
    (hf : LocallySemiFinite p)
    (hu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) p x))
    {Ω : TwoForm B S} (hΩ : IsCompleteKahler Ω) :
    IsCompleteKahler (pullTwo D p Ω) := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  have : FiniteDimensional ℝ D := FiniteDimensional.trans ℝ ℂ D
  have := ChartedSpace.locallyCompactSpace B S
  have := ChartedSpace.locallyCompactSpace D T
  have := complexAtlasSmooth B S
  have := complexAtlasSmooth D T
  have := realAtlasOfComplex B S
  have := realAtlasOfComplex D T
  have h := holomorphic_smooth hp
  have r := smooth_of_complex h
  have hj := pseudoHolomorphic_of_smooth h r
  obtain ⟨closed, b, complete⟩ := hΩ
  have g : Hermitian (complexJ D T) (pullTwo D p Ω) := by
    refine ⟨SmoothTwo.pull r b.1, TypeEleven.pull hj b.2.1, fun z hz => ?_⟩
    rw [diagonal_pull hj, Function.comp_apply]
    exact b.2.2 _ ((map_ne_zero_iff _ (hu z.1)).2 hz)
  exact ⟨ClosedTwo.pull r closed, g, g.complete_of_pullback (continuous_complexJ D T) b
    (continuous_complexJ B S) r hj hf.properOnComponents (fun _ => le_rfl) complete⟩

end NonlinearBKNMorphism.Subfibrations
