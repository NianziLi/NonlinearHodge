import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatJetDecay
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTranslationSource

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F G J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ι : Type*} [Fintype ι]

theorem volterraB_eqOn (B : G →L[ℝ] F →L[ℝ] J) (R : ℝ → E → E → G) {T : ℝ}
    (u v : ℝ × E → F) (h : EqOn u v (Icc 0 T ×ˢ univ)) :
    EqOn (volterraB B R T u) (volterraB B R T v) (Icc 0 T ×ˢ univ) := by
  intro p hp
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  split
  · rename_i hsp
    apply integral_congr_ae
    filter_upwards with z
    rw [h (show (p.1-s,p.2-z) ∈ Icc 0 T ×ˢ univ from
      ⟨⟨(sub_pos.mpr hsp).le,(sub_le_self _ hs.1.le).trans hp.1.2⟩,mem_univ _⟩)]
  · rfl

private theorem kernel_translation (B : G →L[ℝ] F →L[ℝ] J) (R : ℝ → E → E → G)
    {T : ℝ} {P : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ J)}
    (hP : ∀ z u p, P z u p = volterraB B (fun s x y => R s (x+z) (y+z)) T u p)
    (z : E) (u : ℝ × E → F) (v : (ℝ × E) →ᵇ F) (hv : ∀ p, v p = u (p.1,p.2+z))
    (p : ℝ × E) : P z v p = volterraB B R T u (p.1,p.2+z) := by
  rw [hP,show ⇑v = (fun p => u (p.1,p.2+z)) from funext hv]
  exact volterraB_shift B R T u z p

private theorem kernel_field_smooth (B : G →L[ℝ] F →L[ℝ] J) (R : ℝ → E → E → G)
    {T : ℝ} {P : E → ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ J)}
    (hP : ContDiff ℝ ∞ P)
    (he : ∀ z u p, P z u p = volterraB B (fun s x y => R s (x+z) (y+z)) T u p)
    {u : ℝ × E → F} (hs : SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u (p.1,p.2+z))) :
    SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      volterraB B R T u (p.1,p.2+z)) := by
  obtain ⟨U,hU,hu⟩ := hs
  exact ⟨fun z => P z (U z),hP.clm_apply hU,
    fun z => kernel_translation B R he z u (U z) (hu z)⟩

theorem heatFrozenJetSmooth (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    {T : ℝ} (hT : 0 < T)
    {u : ℝ × E → F} (hs : SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u (p.1,p.2+z))) :
    SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      volterra (frozen A) T u (p.1,p.2+z)) ∧
    SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      volterraB (ContinuousLinearMap.smulRightL ℝ E F) (frozenGradient A) T u (p.1,p.2+z)) ∧
    SmoothBoundedFamily (fun z : E => fun p : ℝ × E =>
      volterra (defect e A b) T u (p.1,p.2+z)) := by
  obtain ⟨⟨P,hP,hp⟩,⟨D,hD,hd⟩,⟨R,hR,hr⟩⟩ :=
    heatTranslationOperator (F:=F) e A b hL ha hA hInv hJ heA hsb heb hT
  let B : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  exact ⟨kernel_field_smooth B (frozen A) (T:=T) hP hp hs,
    kernel_field_smooth (ContinuousLinearMap.smulRightL ℝ E F) (frozenGradient A) (T:=T) hD hd hs,
    kernel_field_smooth B (defect e A b) (T:=T) hR hr hs⟩

/-- Uniform triangular bounds for all three operators at any spatial
order, on a single time interval independent of that order. -/
theorem heatFrozenJetDecay (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop,
      ∀ (u : ℝ × E → F), SmoothBoundedFamily (fun z : E => fun p : ℝ × E => u (p.1,p.2+z)) →
      ∀ {M D : ℝ}, 0 ≤ M → 0 ≤ D → ExpBound T a M (dX n u) →
      (∀ j < n, ExpBound T 0 D (dX j u)) →
      ExpBound T a (ε*M+C*D) (dX n (volterra (frozen A) T u)) ∧
      ExpBound T a (ε*M+C*D)
        (dX n (volterraB (ContinuousLinearMap.smulRightL ℝ E F) (frozenGradient A) T u)) ∧
      ExpBound T a (ε*M+C*D) (dX n (volterra (defect e A b) T u)) := by
  obtain ⟨⟨P,hP,hp⟩,⟨D,hD,hd⟩,⟨R,hR,hr⟩⟩ :=
    heatTranslationOperator (F:=F) e A b hL ha hA hInv hJ heA hsb heb hT
  let B : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let B' := ContinuousLinearMap.smulRightL ℝ E F
  have h := fun ε (hε : 0 < ε) => heatVolterraDecay (F:=F) e A b hL ha hi hl hb hT hε
  obtain ⟨C₁,h₁,k₁⟩ := operatorJetDecay hT n (volterra (frozen A) T) P hP
    (kernel_translation B (frozen A) (P:=P) (T:=T) hp)
    (volterraB_eqOn B (frozen A) (T:=T))
    (fun ε hε => (h ε hε).mono fun _ h' u _ hM hu => (h' u hM hu).1)
  obtain ⟨C₂,h₂,k₂⟩ := operatorJetDecay hT n (volterraB B' (frozenGradient A) T) D hD
    (kernel_translation B' (frozenGradient A) (P:=D) (T:=T) hd)
    (volterraB_eqOn B' (frozenGradient A) (T:=T))
    (fun ε hε => (h ε hε).mono fun _ h' u _ hM hu => (h' u hM hu).2.1)
  obtain ⟨C₃,h₃,k₃⟩ := operatorJetDecay hT n (volterra (defect e A b) T) R hR
    (kernel_translation B (defect e A b) (P:=R) (T:=T) hr)
    (volterraB_eqOn B (defect e A b) (T:=T))
    (fun ε hε => (h ε hε).mono fun _ h' u _ hM hu => (h' u hM hu).2.2)
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  intro ε hε
  filter_upwards [k₁ ε hε,k₂ ε hε,k₃ ε hε] with a ha₁ ha₂ ha₃
  intro u hu M D' hM hD' hm hd'
  have hle (c : ℝ) (hc : c ≤ C₁+C₂+C₃) :
      ε*M+c*D' ≤ ε*M+(C₁+C₂+C₃)*D' :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hD')
  exact ⟨fun p hp' => (ha₁ u hu hM hD' hm hd' p hp').trans (hle C₁ (by linarith)),
    fun p hp' => (ha₂ u hu hM hD' hm hd' p hp').trans (hle C₂ (by linarith)),
    fun p hp' => (ha₃ u hu hM hD' hm hd' p hp').trans (hle C₃ (by linarith))⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
