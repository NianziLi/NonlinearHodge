import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialOrder
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalSemilinearSolution

noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

section Translations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ × E → F} {I : Set ℝ} {U : Set E}

theorem translatedJets
    (h : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => w (p.1,p.2+a))) :
    SpatialJets I U 0 w := by
  intro k
  induction k generalizing w with
  | zero =>
    obtain ⟨hc,hs⟩ := spatialSmooth (u:=w) h
    exact ⟨by simpa only [Nat.cast_zero,contDiffOn_zero] using
      (hc.continuousOn (s:=I ×ˢ U)), fun t _ => (hs t).contDiffOn⟩
  | succ k ih =>
    refine ⟨ih h,fun v => ih ?_⟩
    obtain ⟨D,hD,he⟩ := translatedDerivative (u:=w) h
    let L := ContinuousLinearMap.apply ℝ F v
    let B := L.compLeftContinuousBounded (ℝ × E)
    refine ⟨B ∘ D,B.contDiff.comp hD,?_⟩
    intro a p
    exact congrArg (fun T : E →L[ℝ] F => T v) (he a p)

theorem smoothTranslatedEvolution [CompleteSpace F]
    (hI : IsOpen I) (hU : IsOpen U)
    (hw : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => w (p.1,p.2+a)))
    {V : Set (SpatialJetSpace E F)} {N : SpatialJetSpace E F → F}
    (hV : IsOpen V) (hN : ContDiffOn ℝ ∞ N V)
    (hm : MapsTo (spatialJet w) (I ×ˢ U) V)
    (he : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => w (s,x))
      (N (spatialJet w (t,x))) t) :
    ContDiffOn ℝ ∞ w (I ×ˢ U) :=
  smoothEvolution hI hU (translatedJets hw) hV hN hm he

end Translations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


/-- Zero-data solutions of the variable-coefficient semilinear heat
equation with smooth first-order reaction. At positive times the solution
is jointly smooth in all coordinates. The uniform size and gradient
estimates hold up to the initial time. -/
theorem smoothLocalSemilinearHeat (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    (c : E → V) (hc : ContDiff ℝ ∞ c)
    (hec : ∃ d : V, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → c x = d)
    (N : V × F × (E →L[ℝ] F) → F) (hN : ContDiff ℝ ∞ N) :
    ∃ T₀ C : ℝ, 0 < T₀ ∧ 0 ≤ C ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∃ w : ℝ × E → F, Continuous w ∧
        ContDiffOn ℝ ∞ w ((Ioo 0 T) ×ˢ univ) ∧
        SmoothBoundedFamily (fun a : E => fun p : ℝ × E => w (p.1,p.2+a)) ∧
        (∀ t, ContDiff ℝ ∞ (fun x => w (t,x))) ∧
        (∀ p : ℝ × E, (p.1 ≤ 0 → w p = 0) ∧ ‖w p‖ ≤ C*T ∧
          ‖fderiv ℝ (fun y => w (p.1,y)) p.2‖ ≤ C*Real.sqrt T) ∧
        ∀ t : ℝ, 0 < t → t < T → ∀ x : E,
          HasDerivAt (fun s => w (s,x))
            ((∑ i, fderiv ℝ (fderiv ℝ (fun y => w (t,y))) x (A x (e i)) (A x (e i))) +
              fderiv ℝ (fun y => w (t,y)) x (b x) +
              N (c x,w (t,x),fderiv ℝ (fun y => w (t,y)) x)) t := by
  obtain ⟨T₀,C,h₀,hC,h⟩ := localSemilinearHeat e A b hL ha hi hw hl hb
    hA hInv hJ heA hsb heb c hc hec N hN
  refine ⟨T₀,C,h₀,hC,?_⟩
  intro T hT hT'
  obtain ⟨w,hw',hs,hs',hsize,he⟩ := h T hT hT'
  refine ⟨w,hw',?_,hs,hs',hsize,he⟩
  let Q : SpatialJetSpace E F → F := fun z =>
    (∑ i, z.2.2.2 (A z.1 (e i)) (A z.1 (e i))) +
      z.2.2.1 (b z.1) + N (c z.1,z.2.1,z.2.2.1)
  have h₁ (i : ι) : ContDiff ℝ ∞ (fun z : SpatialJetSpace E F => A z.1 (e i)) :=
    (hA.comp contDiff_fst).clm_apply contDiff_const
  have hQ : ContDiff ℝ ∞ Q := by
    refine ContDiff.add (ContDiff.add ?_ ?_) ?_
    · apply ContDiff.sum
      intro i _
      exact ((contDiff_snd.snd.snd.clm_apply (h₁ i)).clm_apply (h₁ i))
    · exact contDiff_snd.snd.fst.clm_apply (hsb.comp contDiff_fst)
    · exact hN.comp ((hc.comp contDiff_fst).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))
  exact smoothTranslatedEvolution isOpen_Ioo isOpen_univ hs isOpen_univ hQ.contDiffOn
    (mapsTo_univ _ _) (fun t ht x _ => he t ht.1 ht.2 x)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
