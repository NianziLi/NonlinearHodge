import NonlinearBKNMorphism.Geometry.HarmonicMetrics.JointVelocityNaturality
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.JointAlphaDerivative

/-! Proposition 5.22. In every common flat sheet the differential of an
admissible fibre map intertwines the two independent Simpson coefficients.
The reductions, compact real forms, and base metrics may differ. -/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Analysis.HarmonicMaps
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {B : KahlerBase.{0}} (X Y : ReductiveOfKahlerType B)
    (p : X.G.AnalyticPresentation) (q : Y.G.AnalyticPresentation)
    [NormedSpace ℝ B.S.model] [IsScalarTower ℝ ℂ B.S.model]
    (K : Subgroup p.G.carrier) (U : Submodule ℝ p.G.model)
    [ChartedSpace U K] [LieGroup 𝓘(ℝ,U) ∞ K]
    (hsplit : Function.Bijective (fun z : U × U =>
      differential U p.G.model K.subtype z.1 + Complex.I • differential U p.G.model K.subtype z.2))
    (hi : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,p.G.model) ∞ K.subtype)
    (L : Subgroup q.G.carrier) (V : Submodule ℝ q.G.model)
    [ChartedSpace V L] [LieGroup 𝓘(ℝ,V) ∞ L]
    (hsplit' : Function.Bijective (fun z : V × V =>
      differential V q.G.model L.subtype z.1 + Complex.I • differential V q.G.model L.subtype z.2))
    (hi' : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,q.G.model) ∞ L.subtype)
    {D : Type} [TopologicalSpace D] {π : D → B.S.carrier}
    {Δ : Type*} [Group Δ] [SMul Δ D] [ContinuousConstSMul Δ D] (δ : Δ →* B.PiOne)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ (γ : Δ) d, π (γ • d) = π d)
    (htrans : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {om : B.S.carrier → (B.S.model →L[ℝ] B.S.model →L[ℝ] ℝ)} (hom : IsKahler om)
    {f : D → p.G.carrier ⧸ K} (hf : harmonicOnQuotient B.S p.G π om K f)
    (hfv : ∀ (γ : Δ) d, f (γ • d) = p.e (X.ρ (δ γ)) • f d)
    {om' : B.S.carrier → (B.S.model →L[ℝ] B.S.model →L[ℝ] ℝ)} (hom' : IsKahler om')
    {f' : D → q.G.carrier ⧸ L} (hf' : harmonicOnQuotient B.S q.G π om' L f')
    (hfv' : ∀ (γ : Δ) d, f' (γ • d) = q.e (Y.ρ (δ γ)) • f' d)
    {s : B.S.carrier} {x : B.S.model} (hx : x ∈ (chartAt B.S.model s).target)
    {τ : B.S.model → D} (ht : LiftGerm π s x τ)
    {a : B.S.model → p.G.carrier} {b : B.S.model → q.G.carrier}
    (ha : ContMDiffAt 𝓘(ℝ,B.S.model) 𝓘(ℝ,p.G.model) ∞ a x)
    (hb : ContMDiffAt 𝓘(ℝ,B.S.model) 𝓘(ℝ,q.G.model) ∞ b x)
    (ea : ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a z) : p.G.carrier ⧸ K) = f (τ z))
    (eb : ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (b z) : q.G.carrier ⧸ L) = f' (τ z))

include hi hi' hc hs hπ htrans hom hf hfv hom' hf' hfv' hx ht ha hb ea eb

theorem admissible_simpson_in_flat_sheet
    (hK : IsCompact (K : Set p.G.carrier)) (hL : IsCompact (L : Set q.G.carrier))
    (F : FlatMorphism X Y) (hF : IsAdmissible F) (v : B.S.model) (y : X.Y.carrier) :
    let _ := X.analyticAction p
    let _ := Y.analyticAction q
    let dψ : X.Y.model →L[ℂ] Y.Y.model := mfderiv 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Y.Y.model) F.ψ y
    dψ (actionField p.G X.Y (simpsonB p.G K U hsplit a x v 0) y) =
      actionField q.G Y.Y (simpsonB q.G L V hsplit' b x v 0) (F.ψ y) ∧
    dψ (actionField p.G X.Y (simpsonT p.G K U hsplit a x v 0) y) =
      actionField q.G Y.Y (simpsonT q.G L V hsplit' b x v 0) (F.ψ y) := by
  let _ := X.analyticAction p
  let _ := Y.analyticAction q
  let _ : CompactSpace B.S.carrier := B.compact
  let _ : ConnectedSpace p.G.carrier := p.connected X.connected
  let _ : LieGroup 𝓘(ℂ,p.G.model) ∞ p.G.carrier := LieGroup.of_le le_top
  let _ : LieGroup 𝓘(ℂ,q.G.model) ∞ q.G.carrier := LieGroup.of_le le_top
  let dψ : X.Y.model →L[ℂ] Y.Y.model := mfderiv 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Y.Y.model) F.ψ y
  have H (w : B.S.model) :
      dψ (actionField p.G X.Y (localAlpha p.G K U hsplit a x w) y) =
        actionField q.G Y.Y (localAlpha q.G L V hsplit' b x w) (F.ψ y) := by
    refine admissible_velocity X Y p q F hF _ _ ?_ y
    intro c d hc₀ hd₀ hct hdt hcv hdv n A hl hr k C hinj hstable
    exact JointGram.jointAlphaDerivative B.S p.G q.G K U hsplit hi L V hsplit' hi'
      hc hs hπ htrans (p.e.toMonoidHom.comp (X.ρ.comp δ)) (q.e.toMonoidHom.comp (Y.ρ.comp δ))
      hom hf hfv hom' hf' hfv' hx ht ha hb ea eb hK hL w
      hc₀ hd₀ hct hdt hcv hdv A hl hr C hinj (fun γ => hstable (δ γ))
  obtain ⟨hb₁,ht₁⟩ := localSimpsonIdentification p.G K U hsplit a x
  obtain ⟨hb₂,ht₂⟩ := localSimpsonIdentification q.G L V hsplit' b x
  change dψ _ = _ ∧ dψ _ = _
  rw [hb₁,hb₂,ht₁,ht₂]
  simp only [flatB,flatT,add_zero,coeff01,coeff10,map_neg,map_smul,map_add,map_sub,
    Pi.neg_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,H,and_self]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
