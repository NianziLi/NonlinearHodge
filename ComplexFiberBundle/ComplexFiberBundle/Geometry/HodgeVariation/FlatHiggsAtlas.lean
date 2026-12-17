import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicAtlasAssembly

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common LocalDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [Group Δ] [MulAction Δ D]


/-- Assemble the local solutions and the local Higgs coefficients
of a horizontal field into a holomorphic principal Higgs cocycle. -/
theorem flatHiggsAtlas (L : LieCharts G) (ss : SemisimpleGroup G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} (M : Δ →* G) {u : Field B Y D}, IsHiggsField B Y π M u →
      (∀ (γ : Δ) d, π (γ • d) = π d) →
      (∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b) →
      ∃ (P : HolomorphicHiggsAtlas (chartAt ℂ : B.carrier → _) L)
        (τ : B.carrier → ℂ → D) (g : B.carrier → ℂ → G),
        FromSheets P π M τ g ∧
        (∀ p, g p (chartAt ℂ p p) = 1) ∧
        (∀ p x, x ∈ P.U p → Siu.LiftGerm π p (chartAt ℂ p x) (τ p) ∧
          ∀ᶠ z in 𝓝 (chartAt ℂ p x), L.BarFrameAt
            (fun w : ℂ => bar B Y (u p (τ p)) w (1:ℂ) 0) (g p) z) ∧
        (∀ p z, P.Φ p z = localAd Y (g p z)⁻¹ (theta B Y (u p (τ p)) z (1:ℂ) 0)) := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  intro π M u hu hπ hfree
  let c : B.carrier → OpenPartialHomeomorph B.carrier ℂ := chartAt ℂ
  have hc (p : B.carrier) : p ∈ (c p).source := mem_chart_source _ _
  choose τ hτ using fun p => (hu.1 p (c p p) ((c p).map_source (hc p))).1
  choose g hg₀ hg using fun p => flat_bar_frame L A genus s hu p (c p p)
    ((c p).map_source (hc p)) (τ p) (hτ p)
  let β := fun p (z : ℂ) => bar B Y (u p (τ p)) z (1:ℂ) 0
  let Φ := fun p (z : ℂ) => localAd Y (g p z)⁻¹ (theta B Y (u p (τ p)) z (1:ℂ) 0)
  let U := fun p => interior {x | x ∈ (c p).source ∧ Siu.LiftGerm π p (c p x) (τ p) ∧
    (∀ᶠ z in 𝓝 (c p x), L.BarFrameAt (β p) (g p) z)}
  have mem (p : B.carrier) : p ∈ U p := by
    apply mem_interior_iff_mem_nhds.mpr
    have hg' : ∀ᶠ z in 𝓝 (c p p), L.BarFrameAt (β p) (g p) z :=
      (hg p).1.mono fun _ h => h.2.2
    have cp := (c p).continuousAt (hc p)
    filter_upwards [(c p).open_source.mem_nhds (hc p),
      cp.eventually (hτ p).eventually_nhds,cp.eventually hg'.eventually_nhds] with y hy ht hf
    exact ⟨hy,ht,hf⟩
  have dom (p : B.carrier) : U p ⊆ (c p).source := fun _ h => (interior_subset h).1
  have hx (p x : B.carrier) (h : x ∈ U p) : Siu.LiftGerm π p (c p x) (τ p) ∧
      (∀ᶠ z in 𝓝 (c p x), L.BarFrameAt (β p) (g p) z) := (interior_subset h).2
  have lift (p x : B.carrier) (h : x ∈ U p) : π (τ p (c p x)) = x :=
    (hx p x h).1.self_of_nhds.2.trans ((c p).left_inv (dom p h))
  have an (p x : B.carrier) (h : x ∈ U p) : AnalyticAt ℂ (Φ p) (c p x) :=
    framed_theta_analytic L ss A genus s hu p _ ((c p).map_source (dom p h))
      (τ p) (hx p x h).1 (g p) (hx p x h).2
  have hl (p q x : B.carrier) (hp : x ∈ U p) (hq : x ∈ U q) : ∃ γ : Δ,
      let φ := c q ∘ (c p).symm
      let t := fun z => (g p z)⁻¹ * (M γ * g q (φ z))
      (∀ᶠ z in 𝓝 (c p x), τ p z = γ • τ q (φ z)) ∧ L.HolInGroup t (c p x) ∧
      Φ p (c p x) = L.frameAd (t (c p x)) (deriv φ (c p x) • Φ q (φ (c p x))) := by
    let φ := c q ∘ (c p).symm
    have he : φ (c p x) = c q x := congrArg (c q) ((c p).left_inv (dom p hp))
    have hm := (c p).map_source (dom p hp)
    have hq' : (c p).symm (c p x) ∈ (c q).source := by
      rw [(c p).left_inv (dom p hp)]
      exact dom q hq
    have ht : Siu.LiftGerm π q (φ (c p x)) (τ q) ∧
        ∀ᶠ z in 𝓝 (φ (c p x)), L.BarFrameAt (β q) (g q) z := by rw [he]; exact hx q x hq
    obtain ⟨γ,hγ,ha,_,_,hF⟩ := framed_theta_overlap L ss A genus s hu hπ hfree p q _
      hm hq' (τ p) (τ q) (hx p x hp).1 ht.1 (g p) (g q) (hx p x hp).2 ht.2
    have hφ : AnalyticAt ℂ φ (c p x) := transition_analytic A genus s p q _ hm hq'
    exact ⟨γ,hγ,⟨(hx p x hp).2.self_of_nhds.1.inv.mul
      (continuousAt_const.mul (ht.2.self_of_nhds.1.comp hφ.continuousAt)),ha.differentiableAt⟩,hF⟩
  obtain ⟨P,hU,hΦ,hP⟩ := assemble_holomorphic_atlas (L := L) hπ hfree M τ g U
    (fun _ => isOpen_interior) mem dom lift Φ an hl
  refine ⟨P,τ,g,hP,hg₀,?_,?_⟩
  · rw [hU]
    exact hx
  · rw [hΦ]
    exact fun _ _ => rfl

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
