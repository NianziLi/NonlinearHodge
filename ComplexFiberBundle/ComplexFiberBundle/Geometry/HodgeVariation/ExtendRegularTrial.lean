import ComplexFiberBundle.Geometry.HodgeVariation.GermsToRelativeIso
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeMarkedExtension

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open SurfaceMarking.MarkedSeparation
open DiskMotion DiskMotion.LocalDirections

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {D : CurveDisks X ι}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {T : Type*} [TopologicalSpace T] [ChartedSpace W T]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace K Y]
  {p : Y → T} [∀ z, ChartedSpace ℂ (Fiber p z)] {t : T}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
  {Λ : Type*} {V : Λ → Set X}
  {M : Cover D B κ}

set_option maxHeartbeats 2400000


namespace ProductComparison
variable [CompactSpace S] [T2Space X] [CompactSpace X] [T2Space Y]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ K]
  [Fintype ι] {g : ℕ}

/-- Any specified central isomorphism from a regular trial extends to the
total spaces with holomorphic representatives of its inverse. -/
theorem trial_extension
    {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (E : P.cover.Embeddings) (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    (hp : Continuous p) {m : ∀ z, S ≃ₜ Fiber p z}
    (hm : RegularMark W K o m) (hz : RegularTrial W K p t)
    {n : ∀ b, S ≃ₜ Fiber E.projection b} (f : Fiber p t ≃ₜ Fiber E.projection E.origin)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    let B := Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ
    letI := E.totalCharts
    RegularMark B (B × ℂ) o n →
      ∃ H : TotalExtension W B K (B × ℂ) o m n f, HasInverse H := by
  let B := Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ
  let _ := E.totalCharts
  dsimp only
  intro hn
  obtain ⟨A,_,_,_,U,ht,ht₀,ha,Λ,V,Z,ho,hv,h₁,h₂,hZ⟩ := hz
  let e := (E.includeFiber E.origin).trans f.symm
  have he : HolomorphicMap e := MarkedMaps.hol_trans E.central_forward hi
  have hr : HolomorphicMap e.symm := MarkedMaps.hol_trans hf E.central_inverse
  let R := Projective.relabel Z e he hr
  have hr₁ : R.m = Subtype.val ∘ e := by
    change Z.m ∘ e = _
    rw [h₁]
  have hr₂ : R.p = U ∘ p := h₂
  have hinj : Function.Injective R.m := by
    rw [hr₁]
    exact Subtype.val_injective.comp e.injective
  have hR := induce_relative E h hg h2 L hL R
    (fun i => (ho i).preimage e.continuous) (fun x => hv (e x)) hinj
  have h' := RelativeCover.regular_germs E R U ha ht₀ (by
    intro i x hx
    rw [hr₁]
    exact hZ i (e x) hx) hR
  have hi' := RelativeCover.HasRegularGerms.iso E R U ht ht₀ ha hp e hr₁ hr₂ hm h' hn
  have he' : e.symm.trans (E.includeFiber E.origin) = f :=
    Homeomorph.ext fun x => (E.includeFiber E.origin).apply_symm_apply (f x)
  rw [he'] at hi'
  exact RelativeIso.total_extension hm hn hi'.some

theorem trial_extension_dim
    {k : ℕ} (hk : k = Module.finrank ℂ D.tangentAtlas.H1)
    {P : LocalDirections D (Fin k)}
    (E : P.cover.Embeddings) (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin k → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ j, x.2 j • D.cocycle (D.potential_is_primitive (P.a j)))
    (hp : Continuous p) {m : ∀ z, S ≃ₜ Fiber p z}
    (hm : RegularMark W K o m) (hz : RegularTrial W K p t)
    {n : ∀ b, S ≃ₜ Fiber E.projection b} (f : Fiber p t ≃ₜ Fiber E.projection E.origin)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    let B := Fin k → ℂ
    letI := E.totalCharts
    RegularMark B (B × ℂ) o n →
      ∃ H : TotalExtension W B K (B × ℂ) o m n f, HasInverse H := by
  subst k
  exact trial_extension E h hg h2 L hL hp hm hz f hf hi

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
