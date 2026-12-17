import ComplexFiberBundle.Geometry.PeriodMaps.CoefficientSpaces
import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.PairingDiscs
import ComplexFiberBundle.Geometry.WeilCriterion.RefineDiscs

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


theorem jumps_of_local [ChartedSpace ℂ S] {O : ι → Opens S}
    {J : ι → ι → S → ℂ →L[ℂ] ℂ} (D : GoodDiscs O J)
    (a : Code (complexCoeff S) ⊤) (f : ι → S → ℂ)
    (hf : ∀ i t, t ∈ O i → a.rep t - f i ∈ complexCoeff S t) :
    ∃ x, HasJumps O f x := by
  have h (i j : ι) : ∃ c, ∀ t, t ∈ O i → t ∈ O j → f j t - f i t = c := by
    let U := (O i : Set S) ∩ O j
    let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (D.pair i j)
    have hl : IsLocallyConstant (fun t : U => f j t.val - f i t.val) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro t
      have ht : f j - f i ∈ complexCoeff S t.val := by
        have hh := (complexCoeff S t.val).sub_mem (hf i _ t.property.1) (hf j _ t.property.2)
        rwa [sub_sub_sub_cancel_left] at hh
      obtain ⟨c,hc⟩ := ht
      filter_upwards [(continuous_subtype_val.tendsto t).eventually hc] with s hs
      exact hs.trans hc.self_of_nhds.symm
    by_cases hn : U.Nonempty
    · obtain ⟨t,ht⟩ := hn
      exact ⟨_,fun u hu hv => hl.apply_eq_of_preconnectedSpace ⟨u,hu,hv⟩ ⟨t,ht⟩⟩
    exact ⟨0,fun t hi hj => (hn ⟨t,hi,hj⟩).elim⟩
  choose x hx using h
  exact ⟨x,hx⟩

variable [ChartedSpace (Coord 1) S]

/-- Remove a single ambient function from every representative germ.
The resulting code represents the same class and has holomorphic germs. -/
theorem holomorphic_code (z : TopOne S) (hz : projection 1 S z = 0) :
    ∃ a : Code (complexCoeff S) ⊤, cls _ a = z ∧
      ∀ x, a.rep x ∈ oxCoeff (Coord 1) S x := by
  obtain ⟨p,rfl⟩ := exists_code _ z
  let K := oxCoeff (Coord 1) S
  let q := (complexToOx 1 S).mapCode p
  have hh : cls K q = 0 := hz
  have he : cochain K q ∈ exacts K := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← linear_cls,hh,map_zero]
  obtain ⟨u,hu⟩ := he
  let a : Code (complexCoeff S) ⊤ :=
    { rep := fun x => p.rep x - u
      lift := by
        intro x _
        obtain ⟨v,hv⟩ := p.lift x trivial
        refine ⟨v - u,?_⟩
        filter_upwards [hv] with y hy
        rwa [sub_sub_sub_cancel_right] }
  refine ⟨a,(eq_classes a p).mpr ⟨u,?_⟩,fun x => hu x⟩
  intro x _
  change p.rep x - (p.rep x - u) - u ∈ complexCoeff S x
  rw [sub_sub_cancel,sub_self]
  exact (complexCoeff S x).zero_mem

theorem local_hol (a : Code (complexCoeff S) ⊤)
    (ha : ∀ x, a.rep x ∈ oxCoeff (Coord 1) S x)
    [ChartedSpace ℂ S] (hh : MDifferentiable IC IY (id : S → S)) (O : ι → Opens S)
    (f : ι → S → ℂ) (hf : ∀ i t, t ∈ O i → a.rep t - f i ∈ complexCoeff S t) :
    ∀ i, MDifferentiableOn IC IC (f i) (O i) := by
  intro i x hx
  have hu := (oxCoeff (Coord 1) S x).sub_mem (ha x)
    (complexToOx 1 S x _ (hf i x hx))
  change a.rep x - (a.rep x - f i) ∈ oxCoeff (Coord 1) S x at hu
  rw [sub_sub_cancel] at hu
  have hd : ∀ᶠ y in 𝓝 x, ContMDiffAt IY IC ⊤ (f i) y := hu
  exact ((hd.self_of_nhds.mdifferentiableAt (by simp)).comp x (hh x)).mdifferentiableWithinAt

variable [IsManifold IY ∞ S] [CompactSpace S] [T2Space S]

theorem scalar_model_compatible (S : Type) [TopologicalSpace S] [ChartedSpace (Coord 1) S]
    [IsManifold IY ∞ S] [CompactSpace S] [T2Space S] :
    ∃ _ : ChartedSpace ℂ S, IsManifold IC ⊤ S ∧ MDifferentiable IC IY (id : S → S) ∧
      MDifferentiable IY IC (id : S → S) := by
  let : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact (Coord 1) S
  have hω : IsManifold IY ⊤ S := by
    apply isManifold_of_contDiffOn
    intro e e' he he'
    have ht := IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := IY) (n := ∞) he)
      (IsManifold.subset_maximalAtlas (I := IY) (n := ∞) he')
    let u := e.symm.trans e'
    have hs : ContDiffOn ℂ ∞ (IY ∘ u ∘ (IY).symm) ((IY).symm ⁻¹' u.source ∩ range IY) := ht.1
    have ho : IsOpen ((IY).symm ⁻¹' u.source ∩ range IY) := by
      simpa only [mfld_simps] using u.open_source
    exact (MultiComplexRegularity.differentiableOn_analyticOnNhd ho
      (hs.differentiableOn (by simp))).contDiffOn ho.uniqueDiffOn
  let Y : ComplexManifold.{0} := {carrier := S,model := Coord 1,smoothAtlas := hω}
  obtain ⟨C,hm,hb,hb'⟩ := FlatCharts.PrincipalGeometry.scalarCharts Y
    (show Module.finrank ℂ (Coord 1) = 1 by simp [Coord])
  exact ⟨C,hm,hb,hb'⟩

theorem scalar_model (S : Type) [TopologicalSpace S] [ChartedSpace (Coord 1) S]
    [IsManifold IY ∞ S] [CompactSpace S] [T2Space S] :
    ∃ _ : ChartedSpace ℂ S, IsManifold IC ⊤ S ∧ MDifferentiable IC IY (id : S → S) := by
  obtain ⟨C,hm,hb,-⟩ := scalar_model_compatible S
  exact ⟨C,hm,hb⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
