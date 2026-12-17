import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicCode

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.WeilCriterion
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
open DirectImage RealPeriod Cohomology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "IY" => 𝓘(ℂ,Coord 1)

variable {S ι : Type} [TopologicalSpace S]

variable [ChartedSpace (Coord 1) S] [IsManifold IY ∞ S] [CompactSpace S] [T2Space S]

/-- A single good cover for both systems of potentials. Its scalar charts are
compatible in both directions with the given complex structure. -/
theorem holomorphic_potentials_compatible (z w : TopOne S)
    (hz : projection 1 S z = 0) (hw : projection 1 S w = 0) :
    ∃ _ : ChartedSpace ℂ S, IsManifold IC ⊤ S ∧
      MDifferentiable IC IY (id : S → S) ∧ MDifferentiable IY IC (id : S → S) ∧
    ∃ (ι : Type) (_ : Fintype ι) (O : ι → Opens S)
      (J : ι → ι → S → ℂ →L[ℂ] ℂ) (_ : GoodDiscs O J),
    ∃ (f g : ι → S → ℂ) (x y : ι → ι → ℂ) (a b : Code (complexCoeff S) ⊤),
      (∀ i, MDifferentiableOn IC IC (f i) (O i)) ∧
      (∀ i, MDifferentiableOn IC IC (g i) (O i)) ∧
      (∀ i, MDifferentiableOn IY IC (f i) (O i)) ∧
      (∀ i, MDifferentiableOn IY IC (g i) (O i)) ∧
      HasJumps O f x ∧ HasJumps O g y ∧ cls _ a = z ∧ cls _ b = w ∧
      (∀ i t, t ∈ O i → a.rep t - f i ∈ complexCoeff S t) ∧
      (∀ i t, t ∈ O i → b.rep t - g i ∈ complexCoeff S t) := by
  classical
  obtain ⟨a,ha,ha'⟩ := holomorphic_code z hz
  obtain ⟨b,hb,hb'⟩ := holomorphic_code w hw
  choose f₀ hf₀ using fun t => a.lift t trivial
  choose g₀ hg₀ using fun t => b.lift t trivial
  let U : S → Opens S := fun t => ⟨interior {y |
    (a.rep y - f₀ t ∈ complexCoeff S y) ∧ (b.rep y - g₀ t ∈ complexCoeff S y)},isOpen_interior⟩
  have cover : ∀ t, ∃ i, t ∈ U i :=
    fun t => ⟨t,mem_interior_iff_mem_nhds.mpr ((hf₀ t).and (hg₀ t))⟩
  obtain ⟨C,hm,hh,hh'⟩ := scalar_model_compatible S
  let : ChartedSpace ℂ S := C
  let : IsManifold IC ⊤ S := hm
  obtain ⟨s,O,J,⟨D⟩,hsub⟩ := Disc.good_discs_exist U cover
  choose k hk using hsub
  let f := fun i => f₀ (k i)
  let g := fun i => g₀ (k i)
  have hfg (i : ↥s) (t : S) (ht : t ∈ O i) :
      a.rep t - f i ∈ complexCoeff S t ∧ b.rep t - g i ∈ complexCoeff S t :=
    interior_subset (hk i ht)
  have hf := fun i t ht => (hfg i t ht).1
  have hg := fun i t ht => (hfg i t ht).2
  obtain ⟨x,hx⟩ := jumps_of_local D a f hf
  obtain ⟨y,hy⟩ := jumps_of_local D b g hg
  have h₁ := local_hol a ha' hh O f hf
  have h₂ := local_hol b hb' hh O g hg
  have transport (u : ↥s → S → ℂ) (hu : ∀ i, MDifferentiableOn IC IC (u i) (O i)) :
      ∀ i, MDifferentiableOn IY IC (u i) (O i) := by
    intro i t ht
    have h := (hu i).mdifferentiableAt ((O i).isOpen.mem_nhds ht)
    exact (h.comp t (hh' t)).mdifferentiableWithinAt
  exact ⟨C,hm,hh,hh',↥s,inferInstance,O,J,D,f,g,x,y,a,b,
    h₁,h₂,transport f h₁,transport g h₂,hx,hy,ha,hb,hf,hg⟩

theorem holomorphic_potentials (z w : TopOne S)
    (hz : projection 1 S z = 0) (hw : projection 1 S w = 0) :
    ∃ _ : ChartedSpace ℂ S, ∃ (ι : Type) (_ : Fintype ι) (O : ι → Opens S)
      (J : ι → ι → S → ℂ →L[ℂ] ℂ) (_ : GoodDiscs O J),
    ∃ (f g : ι → S → ℂ) (x y : ι → ι → ℂ) (a b : Code (complexCoeff S) ⊤),
      (∀ i, MDifferentiableOn IC IC (f i) (O i)) ∧
      (∀ i, MDifferentiableOn IC IC (g i) (O i)) ∧
      HasJumps O f x ∧ HasJumps O g y ∧ cls _ a = z ∧ cls _ b = w ∧
      (∀ i t, t ∈ O i → a.rep t - f i ∈ complexCoeff S t) ∧
      (∀ i t, t ∈ O i → b.rep t - g i ∈ complexCoeff S t) := by
  obtain ⟨C,-,-,-,κ,hκ,O,J,D,f,g,x,y,a,b,h₁,h₂,-,-,hx,hy,ha,hb,hf,hg⟩ :=
    holomorphic_potentials_compatible z w hz hw
  exact ⟨C,κ,hκ,O,J,D,f,g,x,y,a,b,h₁,h₂,hx,hy,ha,hb,hf,hg⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end

