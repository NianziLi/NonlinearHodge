import ComplexFiberBundle.Geometry.HodgeVariation.VariationOnSubdisks
import ComplexFiberBundle.Geometry.HodgeVariation.NonlinearDiskMatching
import ComplexFiberBundle.Geometry.HodgeVariation.DiskQuotient
import ComplexFiberBundle.Geometry.HodgeVariation.TwoFamilyDisks

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [CompactSpace X] {ι : Type} [Fintype ι] {D : CurveDisks X ι}
  {A : Type*} {V : A → Set X} {σ : Type} [Fintype σ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {Y : Type*} [TopologicalSpace Y] {g : ℕ}



private theorem dim_parameters (n : ℕ) : Module.finrank ℂ (Fin n → ℂ) = n := by
  rw [Module.finrank_pi,Fintype.card_fin]

set_option maxHeartbeats 2400000
theorem DiskRefinement.solve_on_disks
    {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (F : DiskRefinement D P.center P.domain V σ)
    (E : P.cover.Embeddings) (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    (Z : RelativeCover V W Y) :
    let B := Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ
    ∃ s : W → Unknown σ B, s 0 = 0 ∧ AnalyticAt ℂ s 0 ∧
      (∀ᶠ t in 𝓝 0, F.disks.tangentAtlas.Matches (F.sourceFamily Z).trans
        (F.target E) t (s t)) ∧
      ∀ᶠ q in 𝓝 (0 : W × Unknown σ B), F.disks.tangentAtlas.Matches (F.sourceFamily Z).trans
        (F.target E) q.1 q.2 ↔ s q.1 = q.2 := by
  have hr : F.disks.tangentAtlas.Model (F.target E) :=
    DiskRefinement.model (N := P.cover) F E
  obtain ⟨C,hc⟩ := hr.variationMap
  have hfin : Module.finrank ℂ (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ) =
      Module.finrank ℂ F.disks.tangentAtlas.H1 :=
    (dim_parameters _).trans (CurveTensor.disk_finrank_eq D h F.disks)
  obtain ⟨L',hL'⟩ := F.augmented_derivative E h hg h2 hfin L hL C hc
    (fun i j z hz => (hr.change i j z hz).2.2)
  exact TrimmedAtlas.solve_trial (F.trial Z) hr hc hL'

/-- A single choice of deformation at the marked curve works for
all tests. After passing to a common finite cover of source and target
the actual nonlinear matching equations have a locally unique
holomorphic solution with the prescribed central identification. -/
theorem solve_marked_deformations {S : Type*} [TopologicalSpace S]
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) (m : S ≃ₜ X) :
    ∃ n, ∃ D : CurveDisks X (Fin n),
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (E : P.cover.Embeddings),
      HolomorphicMap (E.includeFiber E.origin) ∧
      HolomorphicMap (E.includeFiber E.origin).symm ∧
      MovingCharts (E.curveFamily m) ∧ (E.presentation m).InjectiveKS ∧
      ∀ (A W Y : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
        [TopologicalSpace Y] (V : A → Set X) (Z : RelativeCover V W Y),
        (∀ i, IsOpen (V i)) → (∀ x, ∃ i, x ∈ V i) →
          ∃ k, ∃ F : DiskRefinement D P.center P.domain V (Fin k),
            ∃ s : W → Unknown (Fin k) (I → ℂ), s 0 = 0 ∧ AnalyticAt ℂ s 0 ∧
              (∀ᶠ t in 𝓝 0, F.disks.tangentAtlas.Matches (F.sourceFamily Z).trans
                (F.target E) t (s t)) ∧
              ∀ᶠ q in 𝓝 (0 : W × Unknown (Fin k) (I → ℂ)),
                F.disks.tangentAtlas.Matches (F.sourceFamily Z).trans
                  (F.target E) q.1 q.2 ↔ s q.1 = q.2 := by
  obtain ⟨n,D,_⟩ := tangent_disk_system h
  obtain ⟨P,E,hf,hr,hm,hi,L,hL⟩ :=
    Cover.Embeddings.family_with_injectiveKS D h hg h2 m
  refine ⟨n,D,P,E,hf,hr,hm,hi,?_⟩
  intro A W Y _ _ _ _ V Z ho hv
  obtain ⟨k,⟨F⟩⟩ := DiskRefinement.exists_refinement D P.center P.domain V
    P.cover.op (fun i _ hx => center_source i hx) P.cover.all ho hv
  exact ⟨k,F,F.solve_on_disks E h hg h2 L hL Z⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
