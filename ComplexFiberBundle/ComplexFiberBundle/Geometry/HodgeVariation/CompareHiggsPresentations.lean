import ComplexFiberBundle.Geometry.HodgeVariation.ChangeHorizontalPresentation

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [Group G] [TopologicalSpace G]
    {L : LieCharts G} {D : Type} [TopologicalSpace D] {Δ : Type*} [Group Δ] [MulAction Δ D]
    {π : D → X} {M N : Δ →* G} {τ : X → ℂ → D} {g : X → ℂ → G}
    {P : HolomorphicHiggsAtlas (chartAt ℂ : X → _) L}



def SheetLaw (π : D → X) (M : Δ →* G) (u : SheetForm L X D) : Prop :=
  ∀ p : X, ∀ z ∈ (chartAt ℂ p).target, ∀ t s,
    Siu.LiftGerm π p z t → Siu.LiftGerm π p z s →
    ∃ γ : Δ, (∀ᶠ w in 𝓝 z, s w = γ • t w) ∧
      ∀ v, u p s z v = L.frameAd (M γ) (u p t z v)

variable [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]

theorem Presents.iso (ss : SemisimpleGroup G)
    (hfree : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {Q : HolomorphicHiggsAtlas (chartAt ℂ : X → _) L}
    {u : SheetForm L X D} {σ : X → ℂ → D} {h : X → ℂ → G}
    (hu : SheetLaw π M u) (hP : Presents P π M u τ g) (hQ : Presents Q π M u σ h) :
    HolomorphicHiggsAtlas.Iso P Q := by
  apply HolomorphicHiggsAtlas.iso_of_local hfree hP.1 hQ.1
  intro i x hp hq
  obtain ⟨ht,hg,eg⟩ := hP.2 i x hp
  obtain ⟨hs,hh,eh⟩ := hQ.2 i x hq
  have hm := (chartAt ℂ i).map_source (P.dom i hp)
  obtain ⟨γ,hγ,he⟩ := hu i _ hm _ _ ht hs
  have hframe : ∀ᶠ z in 𝓝 (chartAt ℂ i x),
      L.BarFrameAt (bCoeff u i (σ i)) (fun w => M γ * g i w) z := by
    filter_upwards [hg,hγ,(chartAt ℂ i).open_target.mem_nhds hm,
      ht.eventually_nhds,hs.eventually_nhds] with z hz hez hmz htz hsz
    obtain ⟨a,ha,hv⟩ := hu i _ hmz _ _ htz hsz
    have e := hfree (τ i z) (σ i z) (hsz.self_of_nhds.2.trans htz.self_of_nhds.2.symm)
    have ha' := e.unique ha.self_of_nhds.symm hez.symm
    subst a
    apply LieCharts.BarFrameAt.transport (φ := id) hz analyticAt_id (M γ)
    simp only [id_eq,deriv_id,map_one,one_smul,bCoeff,hv,coeff01,map_smul,map_add,map_neg]
  refine ⟨γ,hγ,⟨hh.self_of_nhds.1.inv.mul hframe.self_of_nhds.1,
    (LieCharts.frame_transition_analytic hh hframe).differentiableAt⟩,?_⟩
  have hT : tCoeff u i (σ i) (chartAt ℂ i x) =
      L.frameAd (M γ) (tCoeff u i (τ i) (chartAt ℂ i x)) := by
    simp only [tCoeff,he,coeff10,map_smul,map_sub]
  rw [eh,eg,hT,← frameAd_mul ss,← frameAd_mul ss]
  simp only [mul_assoc,mul_inv_cancel,mul_one]

theorem Presents.iso_of_intertwiner (ss : SemisimpleGroup G)
    (hfree : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {Q : HolomorphicHiggsAtlas (chartAt ℂ : X → _) L}
    {u v : SheetForm L X D} {σ : X → ℂ → D} {h : X → ℂ → G}
    (hv : SheetLaw π N v) (hP : Presents P π M u τ g) (hQ : Presents Q π N v σ h)
    (a : G) (ha : ∀ γ, N γ * a = a * M γ)
    (he : ∀ p : X, ∀ z ∈ (chartAt ℂ p).target, ∀ t, Siu.LiftGerm π p z t →
      ∀ w, v p t z w = L.frameAd a (u p t z w)) :
    HolomorphicHiggsAtlas.Iso P Q :=
  (hP.rebase ss a ha he).iso ss hfree hv hQ

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
