import ComplexFiberBundle.Analysis.HarmonicMaps.HarmonicOrbitDescent
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

/-! Smooth local frames of a stabilizer reduction of the actual flat principal
bundle. The quotient atlas is the one witnessing sheetwise harmonicity. -/

noncomputable section

open NonlinearHodge.PaperGeometry ChartedSpace Filter Set
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.Lemma511 (PrincipalTotal pRep pProj moveP)
open NzLean.NonlinearHarmonicMetrics.Definition515 (harmonicOnQuotient)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion (Sheet)
open NzLean.RelativelyKahlerFibrations.Lemma426 (PrincipalAtlas)
open ComplexFiberBundle.Analysis.HarmonicMaps (harmonicSheetLift)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable (S H : ComplexManifold.{0})
  [NormedSpace ℝ S.model] [NormedSpace ℝ H.model] [Group H.carrier]
  {D : Type} [TopologicalSpace D]

/-- Choose a single local representative smooth at every point near x.
The individual lifts in source coordinates need not agree on overlaps. -/
theorem smoothSheetRepresentatives
    (π : D → S.carrier) (cover : IsCoveringMap π)
    (K : Subgroup H.carrier) (w : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (h : D → H.carrier ⧸ K) (hh : harmonicOnQuotient S H π w K h)
    {U : Set S.carrier} {τ : S.carrier → D} (hτ : Sheet π U τ)
    (x : S.carrier) (hx : x ∈ U) :
    ∃ a : S.carrier → H.carrier, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,H.model) ∞ a y ∧
        (QuotientGroup.mk (a y) : H.carrier ⧸ K) = h (τ y) := by
  have lift := harmonicSheetLift S H π cover w K h hh hτ
  obtain ⟨n,cc,m,hg,_⟩ := hh
  let V := Fin n → ℝ
  let _ : ChartedSpace V (H.carrier ⧸ K) := cc
  let q : H.carrier → H.carrier ⧸ K := QuotientGroup.mk
  have hq : ContMDiff 𝓘(ℝ,H.model) 𝓘(ℝ,V) ∞ q := hg.2.2.2.1
  have hs (y : S.carrier) (hy : y ∈ U) :
      ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,V) ∞ (h ∘ τ) y := by
    obtain ⟨b,hb,he⟩ := lift y hy
    have hf : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,V) ∞
        ((h ∘ τ) ∘ (chartAt S.model y).symm) (chartAt S.model y y) := by
      apply ((hq _).comp _ hb).congr_of_eventuallyEq
      exact he.mono fun _ hz => hz.symm
    apply contMDiffAt_iff_source.mpr
    exact hf.contMDiffWithinAt
  obtain ⟨a,ha⟩ := hg.2.2.2.2.1 (h (τ x))
  refine ⟨a ∘ h ∘ τ,?_⟩
  filter_upwards [hτ.1.mem_nhds hx,(hs x hx).continuousAt.eventually ha] with y hy hay
  exact ⟨hay.2.comp y (hs y hy),hay.1⟩

variable {Γ : Type} [Group Γ] [MulAction Γ D]
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]

omit [NormedSpace ℝ H.model] in
/-- A convenient source of smooth flat frames for holomorphic suspensions. -/
theorem flatSheetsOfHolomorphic [IsScalarTower ℝ ℂ S.model]
    (ρ : Γ →* H.carrier) (π : D → S.carrier)
    (cover : IsCoveringMap π ∧ Function.Surjective π)
    [TopologicalSpace (PrincipalTotal D ρ)] [ChartedSpace T (PrincipalTotal D ρ)]
    (flat : ∀ (U : Set S.carrier) (τ : S.carrier → D), Sheet π U τ → ∀ s ∈ U,
      ContMDiffAt 𝓘(ℂ,S.model) 𝓘(ℂ,T) ∞ (fun z => pRep ρ (τ z) 1) s) :
    ∀ x : S.carrier, ∃ (U : Set S.carrier) (τ : S.carrier → D),
      Sheet π U τ ∧ x ∈ U ∧ ∀ y ∈ U,
        ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,T) ∞ (fun z => pRep ρ (τ z) 1) y := by
  intro x
  obtain ⟨d,hd⟩ := cover.2 x
  obtain ⟨c,hc,he⟩ := cover.1.isLocalHomeomorph d
  have ht : Sheet π c.target c.symm := by
    refine ⟨c.open_target,fun y hy => ⟨c.symm.continuousAt hy,?_⟩⟩
    exact (congrFun he (c.symm y)).trans (c.right_inv hy)
  have hx : x ∈ c.target := by rw [← hd,he]; exact c.map_source hc
  refine ⟨c.target,c.symm,ht,hx,?_⟩
  intro y hy
  have h := flat _ _ ht _ hy
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

/-- In the original principal total space the reduction is locally the K-orbit
of a smooth section. The subgroup need not be given a separate atlas. -/
theorem smoothReductionSections [IsScalarTower ℝ ℂ H.model]
    (ρ : Γ →* H.carrier) (π : D → S.carrier)
    (inv : ∀ γ : Γ, ∀ d : D, π (γ • d) = π d) (cover : IsCoveringMap π)
    (K : Subgroup H.carrier) (w : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (h : D → H.carrier ⧸ K) (hh : harmonicOnQuotient S H π w K h)
    [TopologicalSpace (PrincipalTotal D ρ)] [ChartedSpace T (PrincipalTotal D ρ)]
    (A : PrincipalAtlas ℂ S.model H.model T S.carrier H.carrier (PrincipalTotal D ρ))
    (proj : A.proj = pProj ρ π inv) (act : ∀ p g, A.act (p,g) = moveP ρ p g)
    (flat : ∀ x : S.carrier, ∃ (U : Set S.carrier) (τ : S.carrier → D),
      Sheet π U τ ∧ x ∈ U ∧ ∀ y ∈ U,
        ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,T) ∞ (fun z => pRep ρ (τ z) 1) y)
    (R : Set (PrincipalTotal D ρ))
    (hR : ∀ d g, pRep ρ d g ∈ R ↔ h d = QuotientGroup.mk g) :
    ∀ x : S.carrier, ∃ σ : S.carrier → PrincipalTotal D ρ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,T) ∞ σ y ∧ A.proj (σ y) = y ∧
      ∀ p, A.proj p = y → (p ∈ R ↔ ∃ k : K, A.act (σ y,k.val) = p) := by
  intro x
  obtain ⟨U,τ,hτ,hx,hf⟩ := flat x
  obtain ⟨a,ha⟩ := smoothSheetRepresentatives S H π cover K w h hh hτ x hx
  let σ := fun y => pRep ρ (τ y) (a y)
  have haR : ContMDiff ((𝓘(ℝ,T)).prod (𝓘(ℝ,H.model))) 𝓘(ℝ,T) ∞ A.act := by
    intro z
    have hA := A.regularAct z
    rw [contMDiffAt_iff] at hA ⊢
    exact ⟨hA.1,hA.2.restrict_scalars ℝ⟩
  have eσ : σ = A.act ∘ fun y => (pRep ρ (τ y) 1,a y) := by
    funext y
    rw [Function.comp_apply,act]
    change pRep ρ (τ y) (a y) = pRep ρ (τ y) (1 * a y)
    rw [one_mul]
  refine ⟨σ,?_⟩
  filter_upwards [hτ.1.mem_nhds hx,ha] with y hy hay
  have hπ : A.proj (σ y) = y := by rw [proj]; exact (hτ.2 _ hy).2
  refine ⟨?_,hπ,?_⟩
  · rw [eσ]
    exact (haR _).comp y ((hf y hy).prodMk hay.1)
  · intro p hp
    constructor
    · intro hr
      obtain ⟨g,hg,_⟩ := A.torsor (σ y) p (hπ.trans hp.symm)
      have hmem : pRep ρ (τ y) (a y * g) ∈ R := by
        rw [act] at hg
        change moveP ρ (σ y) g ∈ R
        rwa [hg]
      have hm : (a y)⁻¹ * (a y * g) ∈ K :=
        QuotientGroup.eq.mp (hay.2.trans ((hR _ _).mp hmem))
      rw [inv_mul_cancel_left] at hm
      exact ⟨⟨g,hm⟩,hg⟩
    · rintro ⟨k,rfl⟩
      rw [act]
      change pRep ρ (τ y) (a y * k.val) ∈ R
      apply (hR _ _).mpr
      apply hay.2.symm.trans
      exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact k.property)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
