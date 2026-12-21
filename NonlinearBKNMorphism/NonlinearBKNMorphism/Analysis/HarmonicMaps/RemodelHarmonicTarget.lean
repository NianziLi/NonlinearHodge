import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter Set
open scoped Manifold ContDiff Topology BigOperators
namespace NzLean.NonlinearHarmonicMetrics.Definition515

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace Remodel
variable {B W V P : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] [ChartedSpace W P]

/-- Change the target metric and the target connection by the same linear
coordinate change. This respects Koszul's equation for constant fields. -/
theorem koszul (e : W ≃L[ℝ] V) {m : W → W → W → ℝ} {b : W} {Γ : W → W → W}
    (h : koszulAt m b Γ) :
    koszulAt (fun x u v => m (e.symm x) (e.symm u) (e.symm v)) (e b)
      (fun u v => e (Γ (e.symm u) (e.symm v))) := by
  have der (a c : W) (u : V) :
      fderiv ℝ (fun x => m (e.symm x) a c) (e b) u =
        fderiv ℝ (fun x => m x a c) b (e.symm u) := by
    change fderiv ℝ ((fun x => m x a c) ∘ e.symm) (e b) u = _
    rw [e.symm.comp_right_fderiv,e.symm_apply_apply]
    rfl
  intro u v w
  simp only [e.symm_apply_apply,der]
  exact h (e.symm u) (e.symm v) (e.symm w)

/-- A linear isomorphism of the two target models has vanishing covariant
Hessian with respect to the transported Christoffel coefficients. -/
theorem harmonic (e : W ≃L[ℝ] V) {g : B → B → B → ℝ} {m : W → W → W → ℝ}
    {h : B → W} {b : B} (hh : zeroTensionInCharts g m h b) :
    zeroTensionInCharts g (fun x u v => m (e.symm x) (e.symm u) (e.symm v)) (e ∘ h) b := by
  obtain ⟨hc,n,a,r,ΓB,ΓT,hi,hB,hT,ht⟩ := hh
  let Γ (u v : V) := e (ΓT (e.symm u) (e.symm v))
  refine ⟨e.contDiff.contDiffAt.comp b hc,n,a,r,ΓB,Γ,hi,hB,koszul e hT,?_⟩
  refine HarmonicReduction.tension_comp _ _ ΓB ΓT Γ h e b (hc.of_le (by simp))
    e.contDiff.contDiffAt ?_ ht
  intro x y
  have eq : fderiv ℝ e = fun _ => (e : W →L[ℝ] V) := funext fun _ => e.fderiv
  rw [eq]
  simp [Γ]

/-- Coordinate criterion for smoothness at one point with vector space models. -/
theorem smoothAt {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace B M] [ChartedSpace V N] (f : M → N) (x : M) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ f x ↔
      ContinuousAt f x ∧ ContDiffAt ℝ ∞
        (chartAt V (f x) ∘ f ∘ (chartAt B x).symm) (chartAt B x x) := by
  rw [contMDiffAt_iff,modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ]
  rfl

/-- Replacing each preferred chart by its composite with a linear isomorphism. -/
abbrev charts (e : W ≃L[ℝ] V) (P : Type*) [TopologicalSpace P] [ChartedSpace W P] :
    ChartedSpace V P where
  atlas := Set.range fun x : P => (chartAt W x).trans e.toHomeomorph.toOpenPartialHomeomorph
  chartAt x := (chartAt W x).trans e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source W x,Set.mem_univ _⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem manifold (e : W ≃L[ℝ] V) [IsManifold 𝓘(ℝ,W) ∞ P] :
    letI := charts e P
    IsManifold 𝓘(ℝ,V) ∞ P := by
  let inst := charts e P
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have hz' : e.symm z ∈ ((chartAt W x).symm.trans (chartAt W y)).source :=
    ⟨hz.1.1.2,hz.1.2.1⟩
  have hc := ModelWithCorners.contDiffWithinAt_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,W)) (n := ∞) x)
    (IsManifold.chart_mem_maximalAtlas y) (x := e.symm z)
    (by rw [ModelWithCorners.extendCoordChange_source]; exact ⟨e.symm z,hz',rfl⟩)
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] at hc
  exact (e.contDiff.contDiffAt.comp z
    (hc.comp z e.symm.contDiff.contDiffAt)).contDiffWithinAt

/-- Linear conjugacy of the preferred chart derivatives, including at
points where the underlying coordinate map need not be differentiable. -/
theorem derivative (e : W ≃L[ℝ] V) (f : W → W) (z v : V) :
    e.symm (fderiv ℝ (e ∘ f ∘ e.symm) z v) = fderiv ℝ f (e.symm z) (e.symm v) := by
  rw [e.comp_fderiv,e.symm.comp_right_fderiv]
  exact e.symm_apply_apply _

theorem mapped (e : W ≃L[ℝ] V) (F : P → P) (x : P) (u : V) :
    letI := charts e P
    e.symm (mappedVector F x u) = mappedVector F x (e.symm u) := by
  let inst := charts e P
  have hd := derivative e (fun z => chartAt W (F x) (F ((chartAt W x).symm z)))
    (e (chartAt W x x)) u
  rw [e.symm_apply_apply] at hd
  exact hd

def metric (e : W ≃L[ℝ] V) (h : P → W →L[ℝ] W →L[ℝ] ℝ) (x : P) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (h x).bilinearComp (e.symm : V →L[ℝ] W) (e.symm : V →L[ℝ] W)

theorem pairing (e : W ≃L[ℝ] V) (h : P → W →L[ℝ] W →L[ℝ] ℝ) (x : P) (z a b : V) :
    letI := charts e P
    chartPairing (fun y u v => metric e h y u v) x z a b =
    chartPairing (fun y u v => h y u v) x (e.symm z) (e.symm a) (e.symm b) := by
  let inst := charts e P
  let y := (chartAt W x).symm (e.symm z)
  let f := chartAt W y ∘ (chartAt W x).symm
  change h y (e.symm (fderiv ℝ (e ∘ f ∘ e.symm) z a))
    (e.symm (fderiv ℝ (e ∘ f ∘ e.symm) z b)) = _
  rw [derivative,derivative]
  rfl

theorem post {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
    (e : W ≃L[ℝ] V) {F : M → P} {x : M}
    (h : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,W) ∞ F x) :
    letI := charts e P
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ F x := by
  let inst := charts e P
  rw [smoothAt] at h ⊢
  exact ⟨h.1,e.contDiff.contDiffAt.comp _ h.2⟩

theorem pre {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
    (e : W ≃L[ℝ] V) {F : P → M} {x : P}
    (h : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,B) ∞ F x) :
    letI := charts e P
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,B) ∞ F x := by
  let inst := charts e P
  rw [smoothAt] at h ⊢
  refine ⟨h.1,?_⟩
  change ContDiffAt ℝ ∞ ((chartAt B (F x) ∘ F ∘ (chartAt W x).symm) ∘ e.symm)
    (e (chartAt W x x))
  apply ContDiffAt.comp _ _ e.symm.contDiff.contDiffAt
  rw [e.symm_apply_apply]
  exact h.2

theorem isometry (e : W ≃L[ℝ] V) {h : P → W →L[ℝ] W →L[ℝ] ℝ} {F : P → P}
    (hF : smoothMetricIsometry h F) :
    letI := charts e P
    smoothMetricIsometry (metric e h) F := by
  let inst := charts e P
  refine ⟨hF.1,fun x => post e (pre e (hF.2.1 x)),?_⟩
  intro x u v
  change h (F x) (e.symm (mappedVector F x u)) (e.symm (mappedVector F x v)) = _
  rw [mapped,mapped]
  exact hF.2.2 x (e.symm u) (e.symm v)

/-- The homogeneous metric, local sections and point symmetries survive
a constant linear change of target model. The quotient and all its maps
are unchanged. -/
theorem geometry (G : ComplexManifold.{u}) [NormedSpace ℝ G.model] [Group G.carrier]
    (e : W ≃L[ℝ] V) {p : G.carrier → P} {h : P → W →L[ℝ] W →L[ℝ] ℝ}
    (hg : symmetricQuotientGeometry G p h) :
    letI := charts e P
    symmetricQuotientGeometry G p (metric e h) := by
  let inst := charts e P
  obtain ⟨ht,hs,hm,hp,hsec,hsym,hpos,hsm,hact,href⟩ := hg
  refine ⟨ht,hs,manifold e,fun x => post e (hp x),?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨s,h⟩ := hsec x
    exact ⟨s,h.mono fun _ hy => ⟨hy.1,pre e hy.2⟩⟩
  · exact fun x a b => hsym x (e.symm a) (e.symm b)
  · intro x a ha
    exact hpos x (e.symm a) (fun he => ha (e.symm.injective (he.trans (map_zero _).symm)))
  · intro x z hz u v
    have ht' : e.symm z ∈ (chartAt W x).target := hz.2
    simp_rw [pairing e h]
    exact (hsm x (e.symm z) ht' (e.symm u) (e.symm v)).comp z e.symm.contDiff.contDiffAt
  · intro a
    obtain ⟨L,hl,hi⟩ := hact a
    exact ⟨L,hl,isometry e hi⟩
  · intro x
    obtain ⟨r,hr,hx,hi,hd⟩ := href x
    refine ⟨r,hr,hx,isometry e hi,fun v => e.symm.injective ?_⟩
    rw [mapped,hd,map_neg]

theorem sheets (S : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    {ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ}
    (e : W ≃L[ℝ] V) {h : P → W →L[ℝ] W →L[ℝ] ℝ} {v : D → P}
    (hv : harmonicInSheets S π ωS h v) :
    letI := charts e P
    harmonicInSheets S π ωS (metric e h) v := by
  let inst := charts e P
  refine ⟨hv.1,fun d => ?_⟩
  obtain ⟨σ,hb,hσ,ht⟩ := hv.2 d
  refine ⟨σ,hb,hσ,?_⟩
  have he : chartPairing (fun y u w => metric e h y u w) (v d) =
      fun z u w => chartPairing (fun y a b => h y a b) (v d) (e.symm z) (e.symm u)
        (e.symm w) := funext fun z => funext fun u => funext fun w => pairing e h (v d) z u w
  rw [he]
  exact harmonic e ht

end Remodel

/-- Express any finite-dimensional target model in the real coordinates
required by Definition 5.15. This constructs the atlas and the transported
metric on the given coset space, with the same projection and map. -/
theorem harmonicOnQuotient_of_finite_model (S G : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [NormedSpace ℝ G.model] [Group G.carrier]
    {D : Type u} [TopologicalSpace D] (π : D → S.carrier)
    (ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (K : Subgroup G.carrier) (v : D → G.carrier ⧸ K)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G.carrier ⧸ K)] (m : G.carrier ⧸ K → W →L[ℝ] W →L[ℝ] ℝ)
    (hg : symmetricQuotientGeometry G (QuotientGroup.mk : G.carrier → G.carrier ⧸ K) m)
    (hv : harmonicInSheets S π ωS m v) : harmonicOnQuotient S G π ωS K v := by
  let e : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv
  exact ⟨Module.finrank ℝ W,Remodel.charts e (G.carrier ⧸ K),Remodel.metric e m,
    Remodel.geometry G e hg,Remodel.sheets S e hv⟩

/-- In particular the real submodule from a slice in the complex model of G
requires no additional finite-dimensionality hypothesis. -/
theorem harmonicOnQuotient_of_submodule (S G : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [NormedSpace ℝ G.model] [Group G.carrier]
    [FiniteDimensional ℂ G.model] [IsScalarTower ℝ ℂ G.model]
    {D : Type u} [TopologicalSpace D] (π : D → S.carrier)
    (ωS : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (K : Subgroup G.carrier) (v : D → G.carrier ⧸ K)
    {W : Submodule ℝ G.model} [ChartedSpace W (G.carrier ⧸ K)]
    (m : G.carrier ⧸ K → W →L[ℝ] W →L[ℝ] ℝ)
    (hg : symmetricQuotientGeometry G (QuotientGroup.mk : G.carrier → G.carrier ⧸ K) m)
    (hv : harmonicInSheets S π ωS m v) : harmonicOnQuotient S G π ωS K v := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  exact harmonicOnQuotient_of_finite_model S G π ωS K v m hg hv

end NzLean.NonlinearHarmonicMetrics.Definition515
end
