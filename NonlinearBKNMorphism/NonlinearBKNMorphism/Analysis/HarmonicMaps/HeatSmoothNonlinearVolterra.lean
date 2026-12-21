import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatNonlinearVolterra
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTranslatedReaction
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTranslationSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTranslationOperator

open scoped BoundedContinuousFunction
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


omit [FiniteDimensional ℝ F] in
/-- The frozen Volterra potential preserves smooth translation
families in the uniform norm. -/
theorem translatedPotentialSmooth (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hInv : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hsb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c)
    {u : ℝ × E → F} (hs : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a)))
    {T : ℝ} (hT : 0 < T) :
    SmoothBoundedFamily (fun a : E => fun p : ℝ × E => volterra (frozen A) T u (p.1,p.2+a)) := by
  obtain ⟨⟨P,hP,hp⟩,_⟩ :=
    heatTranslationOperator (F := F) e A b hL ha hA hInv hJ heA hsb heb hT
  obtain ⟨U,hU,hu⟩ := hs
  refine ⟨fun a => P a (U a),hP.clm_apply hU,?_⟩
  intro a p
  have h : ⇑(U a) = fun q => u (q.1,q.2+a) := funext (hu a)
  rw [hp,h]
  exact volterra_shift _ _ u a p


/-- A smooth coefficient-dependent nonlinearity gives smooth spatial
translations of the actual nonlinear source, frozen potential and spatial
gradient, in the supremum norm on the entire time-space cylinder. -/
theorem smoothNonlinearVolterra (e : OrthonormalBasis ι ℝ E)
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
    (c : E → V) (hc : ContDiff ℝ ∞ c)
    (hec : ∃ d : V, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → c x = d)
    (N : V × F × (E →L[ℝ] F) → F) (hN : ContDiff ℝ ∞ N) :
    ∃ T₀ M : ℝ, 0 < T₀ ∧ 0 < M ∧ ∀ T, 0 < T → T ≤ T₀ →
      let B := fun (p : ℝ × E) (y : F) (z : E →L[ℝ] F) => N (c p.2,y,z)
      ∃ u : (ℝ × E) →ᵇ F, ‖u‖ < M ∧ FrozenSourceEquation e A b B T u ∧
        (∀ v : (ℝ × E) →ᵇ F, ‖v‖ ≤ M → FrozenSourceEquation e A b B T v → v = u) ∧
        let w := volterra (frozen A) T u
        SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a)) ∧
        SmoothBoundedFamily (fun a : E => fun p : ℝ × E => w (p.1,p.2+a)) ∧
        SmoothBoundedFamily (fun a : E => fun p : ℝ × E =>
          fderiv ℝ (fun x => w (p.1,x)) (p.2+a)) := by
  obtain ⟨C,hC,hOp⟩ := frozenVolterraOperators (F := F) e A b hL ha hi hl hb hsb.continuous
  obtain ⟨M,K,Q,hK,hQ,heQ,hM,hLip⟩ :=
    translatedReaction (Z := E →L[ℝ] F) c hc hec N hN zero_lt_one
  obtain ⟨T₀,h₀,h⟩ := correction_window C K M zero_lt_one
  have hm := (norm_nonneg _).trans (hM 0)
  refine ⟨T₀,2*M+1,h₀,by positivity,?_⟩
  intro T hT hT'
  obtain ⟨h₁,h₂,h₃⟩ := h T hT hT'
  obtain ⟨P₀,D₀,R₀,hp₀,hd₀,hr₀,hE⟩ := hOp T hT
  obtain ⟨⟨P,hP,hp⟩,⟨D,hD,hd⟩,⟨R,hR,hr⟩⟩ :=
    heatTranslationOperator (F := F) e A b hL ha hA hInv hJ heA hsb heb hT
  have hp' (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      P 0 u p = volterra (frozen A) T u p := by simp only [hp,add_zero]
  have hr' (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      R 0 u p = volterra (defect e A b) T u p := by simp only [hr,add_zero]
  have hd' (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      HasFDerivAt (fun x => volterra (frozen A) T u (p.1,x)) (D 0 u p) p.2 := by
    simp only [hd,add_zero]
    exact frozen_potential_deriv A hL ha hi hA.continuous hT
      u.continuous u.norm_coe_le_norm p.1 p.2
  have ep : P 0 = P₀ := by
    ext u p
    exact (hp' u p).trans (hE u p).1.symm
  have er : R 0 = R₀ := by
    ext u p
    exact (hr' u p).trans (hE u p).2.2.symm
  have ed (u : (ℝ × E) →ᵇ F) : D 0 u = D₀ u := by
    apply BoundedContinuousFunction.ext
    intro p
    have hf := (hE u p).2.1
    simp only [← ep,hp'] at hf
    exact (hd' u p).unique hf
  have hsp (a : E) (u : (ℝ × E) →ᵇ F) : P a (shiftField a u) = shiftField a (P 0 u) := by
    ext p
    rw [shiftField_apply,hp',hp]
    exact volterra_shift _ _ u a p
  have hsr (a : E) (u : (ℝ × E) →ᵇ F) : R a (shiftField a u) = shiftField a (R 0 u) := by
    ext p
    rw [shiftField_apply,hr',hr]
    exact volterra_shift _ _ u a p
  have hsd (a : E) (u : (ℝ × E) →ᵇ F) : D a (shiftField a u) = shiftField a (D 0 u) := by
    apply BoundedContinuousFunction.ext
    intro p
    simp only [shiftField_apply,hd,add_zero]
    exact volterraB_shift _ (frozenGradient A) T u a p
  have hsq (a : E) (u : (ℝ × E) →ᵇ F) (v : (ℝ × E) →ᵇ (E →L[ℝ] F)) :
      Q a (shiftField a u) (shiftField a v) = shiftField a (Q 0 u v) := by
    ext p
    simp only [shiftField_apply,heQ,add_zero]
  obtain ⟨u,hu,hfix,huniq,hsu,hsw,hsd'⟩ :=
    smoothJetCorrection (Z := E →L[ℝ] F) P D R Q hP hD hR hQ hsp hsd hsr hsq hK
      (hM 0) (p := C*T) (d := C*Real.sqrt T) (k := C*Real.sqrt T)
      (by rw [ep]; exact hp₀) (fun v => by rw [ed]; exact hd₀ v)
      (by positivity) (by rw [er]; exact hr₀) h₁ h₂ h₃ (hLip 0)
  have heq (v : (ℝ × E) →ᵇ F) :
      v = Q 0 (P 0 v) (D 0 v) - R 0 v ↔
      FrozenSourceEquation e A b (fun p y z => N (c p.2,y,z)) T v := by
    rw [eq_sub_iff_add_eq]
    constructor
    · intro hv p
      have h' := congrArg (fun g : (ℝ × E) →ᵇ F => g p) hv
      change v p + R 0 v p = Q 0 (P 0 v) (D 0 v) p at h'
      simpa only [hp',hr',heQ,add_zero,(hd' v p).fderiv] using h'
    · intro hv
      apply BoundedContinuousFunction.ext
      intro p
      change v p + R 0 v p = Q 0 (P 0 v) (D 0 v) p
      simpa only [hp',hr',heQ,add_zero,(hd' v p).fderiv] using hv p
  refine ⟨u,hu,(heq u).mp hfix,fun v hv hv' => huniq v hv ((heq v).mpr hv'),
    ⟨_,hsu,fun _ _ => rfl⟩,⟨_,hsw,?_⟩,⟨_,hsd',?_⟩⟩
  · exact fun a p => hp' u (p.1,p.2+a)
  · exact fun a p => (hd' u (p.1,p.2+a)).fderiv.symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
