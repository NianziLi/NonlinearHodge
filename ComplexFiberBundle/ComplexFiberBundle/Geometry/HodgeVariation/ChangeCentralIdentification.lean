import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticMarkedSolutions

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι : Type} {D : CurveDisks X ι}
  {A : Type*} {V : A → Set X} {σ : Type} [Fintype σ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {Y : Type*} [TopologicalSpace Y] {g : ℕ}



variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]

theorem adapted_chart (h : ComplexAtlas X) (x : X) :
    Adapted (chartAt ℂ x) x :=
  ⟨mem_chart_source ℂ x,h x x x (mem_chart_source ℂ x) (mem_chart_source ℂ x),
      h x x x (mem_chart_source ℂ x) (mem_chart_source ℂ x)⟩

/-- Change the identification of the special fiber. This operation
leaves all the coordinates on the total space unchanged. -/
def RelativeCover.recenter (L : RelativeCover V W Y) (f : X ≃ₜ Z)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) (h : ComplexAtlas Z) :
    RelativeCover (fun i => f.symm ⁻¹' V i) W Y where
  p := L.p
  m := L.m ∘ f.symm
  e i := f.symm.toOpenPartialHomeomorph.trans (L.e i)
  E := L.E
  mem i z hz := L.mem i _ hz
  center i z hz := L.center i _ hz
  fst := L.fst
  hol i j z hz hy := L.hol i j _ hz hy
  adapted i z hz := by
    have ha := L.adapted i (f.symm z) hz
    have hb := (adapted_iff (f := f.symm) (adapted_chart h z) ha).mpr (hi z)
    have hc := (adapted_iff (f := f) ha (adapted_chart h (f (f.symm z)))).mpr (hf (f.symm z))
    rw [f.apply_symm_apply] at hc
    exact ⟨⟨mem_univ _,ha.1⟩,hc,hb⟩

theorem solve_with_identification [CompactSpace X] [T2Space X] [Fintype ι]
    {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (E : P.cover.Embeddings) (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    [FiniteDimensional ℂ W] {U : A → Set Z}
    (Z₀ : RelativeCover U W Y) (ho : ∀ i, IsOpen (U i)) (hc : ∀ z, ∃ i, z ∈ U i)
    (f : Z ≃ₜ X) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    let B := Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ
    ∃ k, ∃ F : DiskRefinement D P.center P.domain (fun i => f.symm ⁻¹' U i) (Fin k),
      ∃ s : W → Unknown (Fin k) B, s 0 = 0 ∧ AnalyticAt ℂ s 0 ∧
        ∀ᶠ t in 𝓝 0, F.disks.tangentAtlas.Matches
          (F.sourceFamily (Z₀.recenter f hf hi h)).trans
          (fun i j => (DiskRefinement.targetFamily (M := P.cover) F E).trans j i) t (s t) := by
  obtain ⟨k,⟨F⟩⟩ := DiskRefinement.exists_refinement D P.center P.domain
    (fun i => f.symm ⁻¹' U i) P.cover.op (fun i _ hx => center_source i hx) P.cover.all
    (fun i => (ho i).preimage f.symm.continuous) (fun x => hc (f.symm x))
  obtain ⟨s,hs,ha,hm,_⟩ := F.solve_on_disks E h hg h2 L hL (Z₀.recenter f hf hi h)
  exact ⟨k,F,s,hs,ha,hm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
