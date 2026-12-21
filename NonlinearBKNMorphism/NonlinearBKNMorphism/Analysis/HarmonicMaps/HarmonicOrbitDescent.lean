import Batteries.Tactic.OpenPrivate
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical InSheets flatForm principalForm
    smoothClosed_iff_coordinates holomorphicAction_iff_coordinates)
open NzLean.NonlinearHarmonicMetrics.Corollary513
  (metricOrbit metricStabilizer MetricInFrames fiberwiseKahlerOrbitEquivalence)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.Corollary513 (FormField inversePullAction)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion (Joint InCoordinates Sheet)
open Set

namespace ComplexFiberBundle.Analysis.HarmonicMaps

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6

universe u

open private varyingPull jointCongr from NonlinearBKNMorphism.Geometry.FlatBundles.FlatFrameSmoothnessCriterion

/-- A harmonic map in Definition 5.15 has smooth local coset representatives
in the coordinates of any sheet. The sheet used to test the tension can
differ from the one used to trivialize the suspension. -/
theorem harmonicSheetLift
    (S G : ComplexManifold.{u}) [NormedSpace ℝ S.model] [NormedSpace ℝ G.model]
    [Group G.carrier] {D : Type u} [TopologicalSpace D]
    (π : D → S.carrier) (hc : IsCoveringMap π)
    (w : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (K : Subgroup G.carrier) (h : D → G.carrier ⧸ K)
    (hh : harmonicOnQuotient S G π w K h)
    {U : Set S.carrier} {τ : S.carrier → D} (hτ : Sheet π U τ)
    (s : S.carrier) (hs : s ∈ U) :
    let χ := chartAt S.model s
    let b := χ s
    ∃ a : S.model → G.carrier,
      ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a b ∧
      ∀ᶠ z in 𝓝 b, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = h (τ (χ.symm z)) := by
  intro χ b
  obtain ⟨n,A,m,hg,harm⟩ := hh
  let V := Fin n → ℝ
  let _ : ChartedSpace V (G.carrier ⧸ K) := A
  have hx := harm.2 (τ s)
  dsimp only at hx
  rw [(hτ.2 s hs).2] at hx
  obtain ⟨σ,hsig,hπ,ht⟩ := hx
  have hsigc : ContinuousAt σ b := hπ.self_of_nhds.1
  let F := fun z => h (σ z)
  let φ := chartAt V (h (τ s))
  have hF : F b = h (τ s) := congrArg h hsig
  have hFc : ContinuousAt F b := harm.1.continuousAt.comp hsigc
  have hFd : ContDiffAt ℝ ∞ (fun z => φ (F z)) b := ht.1
  have hFm : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,V) ∞ F b := by
    refine contMDiffAt_iff_target.mpr ⟨hFc, ?_⟩
    rw [hF]
    exact hFd.contMDiffAt
  obtain ⟨a,ha⟩ := hg.2.2.2.2.1 (F b)
  refine ⟨a ∘ F, ha.self_of_nhds.2.comp b hFm, ?_⟩
  have hb : χ.symm b = s := χ.left_inv (mem_chart_source _ _)
  have hχ : ContinuousAt χ.symm b := χ.symm.continuousAt
    (χ.map_source (mem_chart_source _ _))
  have hτc : ContinuousAt (τ ∘ χ.symm) b :=
    (show ContinuousAt τ (χ.symm b) by rw [hb]; exact (hτ.2 s hs).1).comp hχ
  obtain ⟨e,he,hmap⟩ := hc.isLocalHomeomorph (τ s)
  have hs1 : σ b ∈ e.source := by rw [hsig]; exact he
  have hs2 : (τ ∘ χ.symm) b ∈ e.source := by simp only [Function.comp_apply,hb]; exact he
  have hu : χ.symm b ∈ U := by rw [hb]; exact hs
  filter_upwards [hFc.eventually ha, hπ, hχ.eventually (hτ.1.mem_nhds hu),
    hsigc.eventually (e.open_source.mem_nhds hs1),
    hτc.eventually (e.open_source.mem_nhds hs2)] with z hz hp hzU h1 h2
  refine hz.1.trans (congrArg h (e.injOn h1 h2 ?_))
  rw [← hmap, hp.2, (hτ.2 _ hzU).2]

private theorem inverseLeg
    (G : ComplexManifold.{u}) [NormedSpace ℝ G.model]
    [IsScalarTower ℝ ℂ G.model] [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] :
    ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ (fun g : G.carrier => g⁻¹) := by
  intro g
  have hc := contMDiffAt_iff.mp (contMDiff_inv 𝓘(ℂ,G.model) ∞ g)
  exact contMDiffAt_iff.mpr ⟨hc.1, hc.2.restrict_scalars ℝ⟩

/-- Joint smoothness on the covering times the fiber, including the
derivative of the inverse action in the fiber variable. -/
theorem harmonicOrbitInSheets
    (S G Y : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] [FiniteDimensional ℂ Y.model]
    [MulAction G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    {D : Type u} [TopologicalSpace D]
    (π : D → S.carrier) (hc : IsCoveringMap π)
    (w : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (ωY : {v : FormField Y.model Y.carrier // IsKahler v})
    (K : Subgroup G.carrier) (h : D → G.carrier ⧸ K)
    (hh : harmonicOnQuotient S G π w K h)
    (q : G.carrier ⧸ K → FormField Y.model Y.carrier)
    (hq : ∀ g : G.carrier, q (QuotientGroup.mk g) =
      pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) :
    InSheets S.model π (fun d => q (h d)) := by
  intro U τ hτ s hs
  let b := chartAt S.model s s
  obtain ⟨a,ha,he⟩ := harmonicSheetLift S G π hc w K h hh hτ s hs
  have hi := contMDiffAt_iff_target.mp ((inverseLeg G (a b)).comp b ha)
  have hi' : InCoordinates G.model (fun z => (a z)⁻¹) b :=
    ⟨hi.1,hi.2.contDiffAt⟩
  have hcst : Joint (fun _ : S.model => ωY.val) b := by
    intro c z hz
    exact ((kahler_metric_coordinates Y ωY.val).mp ωY.property).2.1 c z hz
      |>.comp (b,z) contDiffAt_snd
  apply jointCongr (varyingPull hol hcst hi')
  filter_upwards [he] with z hz
  exact (congrArg q hz.symm).trans (hq (a z))

/-- Membership in the unitary reduction is exactly equality of cosets.
The two inverses in the left action on forms are important here. -/
theorem principalOrbitFrame_iff
    (G Y : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [NormedSpace ℝ Y.model]
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (ωY : FormField Y.model Y.carrier)
    (q : (G.carrier ⧸ metricStabilizer hol ωY) ≃ ↥(metricOrbit hol ωY))
    (hq : ∀ g : G.carrier, (q (QuotientGroup.mk g)).val =
      pullTwo ωY (fun y : Y.carrier => g⁻¹ • y))
    (x : G.carrier ⧸ metricStabilizer hol ωY) (g : G.carrier) :
    pullTwo (q x).val (fun y : Y.carrier => g • y) = ωY ↔
      x = QuotientGroup.mk g := by
  let _ := inversePullAction hol
  have hm : pullTwo (q x).val (fun y : Y.carrier => g • y) = g⁻¹ • (q x).val := by
    change _ = pullTwo (q x).val (fun y : Y.carrier => g⁻¹⁻¹ • y)
    rw [inv_inv]
  rw [hm, inv_smul_eq_iff]
  have hg : (q (QuotientGroup.mk g)).val = g • ωY := hq g
  rw [← hg]
  exact ⟨fun e => q.injective (Subtype.ext e), fun e => by rw [e]⟩

variable (S G Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
       (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)) ∧
      (∃ d₀ : D, π d₀ = s₀ ∧
        ∀ (c : Path s₀ s₀) (d : D),
          (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
            d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))

variable
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (h514 : reductiveWithCompactRealForm G (metricStabilizer hol ωY.val))

/-- The metric assertion in Theorem 5.16. The point of the orbit
determines the descended metric in each flat frame. Its unitary principal
frames are precisely the representatives of the given coset. -/
theorem harmonicOrbitDescent
    (h : D → G.carrier ⧸ metricStabilizer hol ωY.val)
    (he : ∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d)
    (hh : harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val) h) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    ∃ ωXS : {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η},
      IsGHarmonic S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS ∧
      MetricInFrames ρ C ωY.val ωXS.val ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g := by
  intro C
  let corr := fiberwiseKahlerOrbitEquivalence S G Y hol s₀ ρ π cover deck.1 ωY
  let q := Classical.choose corr.1
  have hq : ∀ g : G.carrier, (q (QuotientGroup.mk g)).val =
      pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y) := Classical.choose_spec corr.1
  let e := Classical.choose (ExistsUnique.exists corr.2.2.2.2)
  have hE := Classical.choose_spec (ExistsUnique.exists corr.2.2.2.2)
  have sm := harmonicOrbitInSheets S G Y hol π cover.1 ωS.val ωY
    (metricStabilizer hol ωY.val) h hh (fun x => (q x).val) hq
  have eqv (γ : FundamentalGroup S.carrier s₀) (d : D) :
      (q (h (γ • d))).val = pullTwo (q (h d)).val
        (fun y : Y.carrier => (ρ γ)⁻¹ • y) := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    rw [he, ← hg]
    change (q (QuotientGroup.mk (ρ γ * g))).val = _
    rw [hq,hq]
    exact (inversePullAction hol).mul_smul (ρ γ) g ωY.val
  let H : {f : D → ↥(metricOrbit hol ωY.val) //
      InSheets S.model π (fun d => (f d).val) ∧
      ∀ (γ : FundamentalGroup S.carrier s₀) (d : D),
        (f (γ • d)).val = pullTwo (f d).val
          (fun y : Y.carrier => (ρ γ)⁻¹ • y)} := ⟨fun d => q (h d),sm,eqv⟩
  let η := e.symm H
  refine ⟨⟨η.val,η.property.1,η.property.2.1⟩, ?_, (corr.2.2.2.1 η).1, ?_, ?_⟩
  · refine ⟨H,rfl,?_⟩
    change harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val)
      (fun d => q.symm (q (h d)))
    simpa only [Equiv.symm_apply_apply] using hh
  · intro d g hd
    refine (hE.2.1 H d).trans ?_
    change (q (h d)).val = _
    rw [hd,hq]
  · intro d g
    exact (iff_of_eq (congrArg (fun f => f = ωY.val) (hE.2.2.1 H d g))).trans
      (principalOrbitFrame_iff G Y hol ωY.val q hq (h d) g)

/-- Conversely, an arbitrary G-harmonic fiber metric, as used in
Proposition 5.19, recovers a unique equivariant harmonic map. The
principal frames pulling the metric back to the reference form recover
the very same map pointwise, without choosing a global section of G/K. -/
theorem harmonicOrbitRecovery
    (ωXS :
      let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
      {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η})
    (hω : IsGHarmonic S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    ∃! h : D → G.carrier ⧸ metricStabilizer hol ωY.val,
      (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d) ∧
      harmonicOnQuotient S G π ωS.val (metricStabilizer hol ωY.val) h ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g := by
  intro C
  obtain ⟨_, _, q, hq, H, _, he, _, hf, hp, _, hh⟩ :=
    IsGHarmonic.readout S G Y hol s₀ ρ π cover deck ωS ωY h514 ωXS hω
  let h := fun d => q.symm (H d)
  have hH (d : D) : q (h d) = H d := q.apply_symm_apply _
  have framed (d : D) (g : G.carrier) :
      principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔ h d = QuotientGroup.mk g := by
    rw [hp, ← hH d]
    exact principalOrbitFrame_iff G Y hol ωY.val q hq (h d) g
  refine ⟨h, ⟨?_,hh,?_,framed⟩, ?_⟩
  · intro γ d
    apply q.injective
    rw [hH]
    apply Subtype.ext
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    rw [he, ← hH d, ← hg]
    change _ = (q (QuotientGroup.mk (ρ γ * g))).val
    rw [hq,hq]
    exact ((inversePullAction hol).mul_smul (ρ γ) g ωY.val).symm
  · intro d g hd
    rw [hf, ← hH d, hd, hq]
  · intro h' hh'
    funext d
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
    exact ((hh'.2.2.2 d g).mp ((framed d g).mpr hg.symm)).trans hg

end ComplexFiberBundle.Analysis.HarmonicMaps
end
