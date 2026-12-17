import ComplexFiberBundle.Geometry.HodgeVariation.MovingDiskTrial
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticMarkedSolutions
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeInverse

noncomputable section
open Filter Topology Set
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedSeparation
open DiskMotion DiskMotion.LocalDirections TrimmedAtlas

set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  {ι : Type} [Fintype ι] {D : CurveDisks X ι}
  {Λ : Type*} {V : Λ → Set X}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {Y : Type*} [TopologicalSpace Y]

/-- Explicit local maps into the moving family and back from its pullback,
with their analytic expressions on all the small central disks. -/
def locallyInduced {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (E : P.cover.Embeddings) (Z : RelativeCover V A Y) : Prop :=
  let B := Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ
  ∃ k, ∃ F : DiskRefinement D P.center P.domain V (Fin k),
    let L := F.sourceFamily Z
    let N := DiskRefinement.targetFamily (M := P.cover) F E
    ∃ (s : A → Unknown (Fin k) B) (H : Y → B × X) (G : A × B × X → Y),
      s 0 = 0 ∧ AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ (fun t => (s t).2) 0 ∧
      (∀ᶠ t in 𝓝 (0:A), (s t).2 ∈ E.V) ∧
      (∀ᶠ q in 𝓝 (0 : A × Unknown (Fin k) B),
        F.disks.tangentAtlas.Matches L.trans (fun i j => N.trans j i) q.1 q.2 ↔ s q.1 = q.2) ∧
      (∀ x, H (Z.m x) = (0,x) ∧ G (0,0,x) = Z.m x) ∧
      (∀ x, ∀ᶠ y in 𝓝 (Z.m x),
        ContinuousAt H y ∧ (H y).1 = (s (Z.p y)).2 ∧ G (Z.p y,H y) = y) ∧
      (∀ x, ∀ᶠ q in 𝓝 ((0:A),(0:B),x), q.2.1 = (s q.1).2 →
        ContinuousWithinAt G {r | r.2.1 = (s r.1).2} q ∧ Z.p (G q) = q.1 ∧ H (G q) = q.2) ∧
      (∀ x i, x ∈ (F.disks.d i).inner (1/4) →
        AnalyticAt ℂ (N.E i ∘ H ∘ (L.E i).symm) (0,F.disks.e i x) ∧
        AnalyticAt ℂ (L.E i ∘ G ∘ N.inPullbackChart s i) (0,F.disks.e i x)) ∧
      (∀ x i, x ∈ (F.disks.d i).inner (1/4) → ∀ᶠ y in 𝓝 (Z.m x),
        H y ∈ (N.E i).source ∧ N.E i (H y) = L.value s i y) ∧
      (∀ i, ∃ e : OpenPartialHomeomorph (A × ℂ) (A × ℂ), ⇑e = liftChart s i ∧
        (∀ q ∈ e.source, AnalyticAt ℂ e q ∧ AnalyticAt ℂ e.symm (e q)) ∧
        ∀ x ∈ (F.disks.d i).inner (1/4), ∀ᶠ q in 𝓝 ((0:A),(0:B),x), q.2.1 = (s q.1).2 →
          (q.1,(N.E i q.2).2) ∈ e.target ∧ G q ∈ (L.E i).source ∧
            L.E i (G q) = e.symm (q.1,(N.E i q.2).2))

variable [CompactSpace X] {g : ℕ}

/-- The same moving family works for any source with adapted relative
coordinates. Only the finite disk refinement depends on the source. -/
theorem induce_relative [T2Space Y] [FiniteDimensional ℂ A]
    {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (E : P.cover.Embeddings) (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    (Z : RelativeCover V A Y) (ho : ∀ i, IsOpen (V i)) (hv : ∀ x, ∃ i, x ∈ V i)
    (hz : Function.Injective Z.m) : locallyInduced E Z := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨k,⟨F⟩⟩ := DiskRefinement.exists_refinement D P.center P.domain V P.cover.op
    (fun i _ hx => center_source i hx) P.cover.all ho hv
  obtain ⟨s,hs,ha,hm,hu⟩ := F.solve_on_disks E h hg h2 L hL Z
  let N := DiskRefinement.targetFamily (M := P.cover) F E
  have hn : Function.Injective N.m := fun _ _ he => congrArg Prod.snd he
  obtain ⟨H,G,h₁,h₂,h₃,h₄,h₅⟩ := (F.sourceFamily Z).relative_inverse N hs ha hm hz hn
  have hφ : AnalyticAt ℂ (fun t => (s t).2) 0 := analyticAt_snd.comp ha
  have hV : (s 0).2 ∈ E.V := by rw [hs]; exact E.zero
  refine ⟨k,F,s,H,G,hs,ha,hφ,hφ.continuousAt.eventually (E.op.eventually_mem hV),
    hu,h₁,h₂,h₃,?_,h₄,h₅⟩
  intro x i hi
  refine ⟨(F.sourceFamily Z).analytic_forward N ha hi ((h₄ x i hi).mono fun _ h => h.2),?_⟩
  obtain ⟨e,_,he,hg⟩ := h₅ i
  exact (F.sourceFamily Z).analytic_backward N hs ha hi he
    ((hg x hi).mono fun _ h hp => ⟨(h hp).1,(h hp).2.2⟩)

/-- A fixed model at X yields analytic local comparisons with all smooth
projective families and with all moving families at arbitrary parameters,
for every specified middle-fiber biholomorphism. -/
theorem common_local_model {Surface : Type*} [TopologicalSpace Surface]
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) (m : Surface ≃ₜ X) :
    ∃ n, ∃ D : CurveDisks X (Fin n),
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (E : P.cover.Embeddings),
      HolomorphicMap (E.includeFiber E.origin) ∧ HolomorphicMap (E.includeFiber E.origin).symm ∧
      MovingCharts (E.curveFamily m) ∧ (E.presentation m).InjectiveKS ∧
      (∀ (S Y : Type*) [TopologicalSpace S] [TopologicalSpace Y] [T2Space Y] (f : Y → S)
        (A : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t)) (s : S)
        (q : X ≃ₜ CurveFiber f s),
        let _ := Projective.charts A hn s
        ∀ (hq : HolomorphicMap q) (hr : HolomorphicMap q.symm),
          locallyInduced E (Projective.relabel (Projective.relative A hn s) q hq hr)) ∧
      (∀ (W Y : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
        [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {σ τ : Type}
        {C : CurveDisks Y σ} {N : Cover C W τ} (T : N.Embeddings) (a : T.base)
        (q : X ≃ₜ Fiber T.projection a) (hq : HolomorphicMap q) (hr : HolomorphicMap q.symm),
          locallyInduced E (Projective.relabel (T.atParameter a) q hq hr)) := by
  obtain ⟨n,D,_⟩ := tangent_disk_system h
  obtain ⟨P,E,hf,hr,hm,hi,L,hL⟩ := Cover.Embeddings.family_with_injectiveKS D h hg h2 m
  refine ⟨n,D,P,E,hf,hr,hm,hi,?_,?_⟩
  · intro S Y _ _ _ f A hn s q _ hq hq'
    exact induce_relative E h hg h2 L hL _
      (fun i => (Projective.open_V A s i).preimage q.continuous)
      (fun x => Projective.cover_V A s (q x))
      (fun _ _ he => q.injective (Subtype.ext he))
  · intro W Y _ _ _ _ _ _ σ τ C N T a q hq hq'
    exact induce_relative E h hg h2 L hL _
      (fun i => (T.middle_open a i).preimage q.continuous)
      (fun x => T.middle_cover a (q x))
      (fun _ _ he => q.injective (Subtype.ext he))

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
