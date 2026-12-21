import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatParametrixCorrection

open scoped BoundedContinuousFunction
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι]


section Operators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem bound_to_operator (f : X → Y) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x y, f (x-y) = f x - f y) (hb : ∀ x, ‖f x‖ ≤ B * ‖x‖) :
    ∃ L : X →L[ℝ] Y, ‖L‖ ≤ B ∧ ∀ x, L x = f x := by
  have hc : LipschitzWith ⟨B,hB⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← hs]
    exact hb _
  let L := (AddMonoidHom.ofMapSub f hs).toRealLinearMap hc.continuous
  exact ⟨L,L.opNorm_le_bound hB hb,fun _ => rfl⟩

end Operators

/-- A dominated Volterra kernel induces an actual bounded real-linear
operator on bounded continuous space-time sources. -/
theorem volterraOperator (R : ℝ → E → E → ℝ) (T : ℝ) (H : ℝ → E → ℝ)
    (hR : ∀ {s : ℝ}, 0 < s → ∀ x y : E,
      ContinuousAt (fun p : ℝ × E × E => R p.1 p.2.1 p.2.2) (s,x,y))
    (hI : IntegrableOn (fun s => ∫ z, H s z) (Ioo 0 T))
    (hS : ∀ {s : ℝ}, 0 < s → Integrable (H s))
    (hb : ∀ {s : ℝ}, 0 < s → ∀ x z, |R s x (x-z)| ≤ H s z)
    {B : ℝ} (hB : 0 ≤ B) (h : (∫ s in Ioo 0 T, ∫ z, H s z) ≤ B) :
    ∃ L : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F),
      ‖L‖ ≤ B ∧ ∀ u p, L u p = volterra R T u p := by
  have hh (u : (ℝ × E) →ᵇ F) :=
    volterra_bound R T H hR hI hS hb u.continuous u.norm_coe_le_norm
  let f := fun u : (ℝ × E) →ᵇ F =>
    BoundedContinuousFunction.ofNormedAddCommGroup (volterra R T u)
      (hh u).1 (B * ‖u‖) (fun p => ((hh u).2 p).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  have hs (u v : (ℝ × E) →ᵇ F) : f (u-v) = f u - f v := by
    ext p
    exact congrFun (volterra_sub R T H hR hI hS hb u.continuous v.continuous
      u.norm_coe_le_norm v.norm_coe_le_norm) p
  have hb' (u : (ℝ × E) →ᵇ F) : ‖f u‖ ≤ B * ‖u‖ :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p =>
      ((hh u).2 p).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  obtain ⟨L,hL,he⟩ := bound_to_operator f hB hs hb'
  exact ⟨L,hL,fun u p => by rw [he]; rfl⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem gradient_operator (P : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : (ℝ × E) →ᵇ F,
      let dw := fun p : ℝ × E => fderiv ℝ (fun x => P u (p.1,x)) p.2
      Continuous dw ∧ ∀ p, HasFDerivAt (fun x => P u (p.1,x)) (dw p) p.2 ∧
        ‖dw p‖ ≤ B * ‖u‖) :
    ∃ D : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ (E →L[ℝ] F)), (∀ u, ‖D u‖ ≤ B * ‖u‖) ∧
      ∀ u p, HasFDerivAt (fun x => P u (p.1,x)) (D u p) p.2 := by
  let f := fun u : (ℝ × E) →ᵇ F =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (h u).1 (B * ‖u‖)
      (fun p => ((h u).2 p).2)
  have hf (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      HasFDerivAt (fun x => P u (p.1,x)) (f u p) p.2 := ((h u).2 p).1
  have hs (u v : (ℝ × E) →ᵇ F) : f (u-v) = f u - f v := by
    apply BoundedContinuousFunction.ext
    intro p
    have h' := hf (u-v) p
    rw [map_sub] at h'
    exact h'.unique ((hf u p).sub (hf v p))
  have hb' (u : (ℝ × E) →ᵇ F) : ‖f u‖ ≤ B * ‖u‖ :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p => ((h u).2 p).2
  obtain ⟨D,hD,he⟩ := bound_to_operator f hB hs hb'
  exact ⟨D,fun u => by rw [he]; exact hb' u,fun u p => by rw [he]; exact hf u p⟩


/-- Realize the frozen potential, its spatial gradient, and the residual
as bounded linear maps on the same source space, with one constant for
all positive truncation times. -/
theorem frozenVolterraOperators (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 0 < T →
      ∃ (P : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F))
        (D : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ (E →L[ℝ] F)))
        (R : ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ F)),
      ‖P‖ ≤ C*T ∧ (∀ u, ‖D u‖ ≤ C*Real.sqrt T*‖u‖) ∧ ‖R‖ ≤ C*Real.sqrt T ∧
      ∀ u p, P u p = volterra (frozen A) T u p ∧
        HasFDerivAt (fun x => P u (p.1,x)) (D u p) p.2 ∧
        R u p = volterra (defect e A b) T u p := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨C,hC,hK⟩ := frozen_bound A hL ha hi
  have hE := gaussianEnvelope (D := C) (E := E) hL'
  obtain ⟨D,hD,hG⟩ := potentialGradientBound (F := F) A hL ha hi hA.continuous
  obtain ⟨d,hd,hΔ⟩ := defect_majorized e A b hL ha hi hl hb
  obtain ⟨M,hM,hU⟩ := majorantEnvelope (E := E) (mul_pos hL' hL') hd
  let B := C + D + M
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro T hT
  have hK' {s : ℝ} (hs : 0 < s) (x z : E) :
      |frozen A s x (x-z)| ≤ C * kernel (L^2*s) z := by
    simpa only [sub_sub_cancel] using hK hs x (x-z)
  have hΔ' {s : ℝ} (hs : 0 < s) (x z : E) :
      |defect e A b s x (x-z)| ≤ d * majorant (L*L) s z := by
    simpa only [sub_sub_cancel] using hΔ hs x (x-z)
  obtain ⟨P,hP,hp⟩ := volterraOperator (F := F) (frozen A) T _ (frozen_continuous A hA.continuous)
    (hE.2 hT).1 hE.1 hK' (mul_nonneg hC hT.le) (hE.2 hT).2
  obtain ⟨R,hR,hr⟩ := volterraOperator (F := F) (defect e A b) T _
    (defect_continuous e A b hA.continuous hc) (hU.2 hT).1 hU.1 hΔ'
    (mul_nonneg hM (Real.sqrt_nonneg T)) (hU.2 hT).2
  obtain ⟨J,hJ,hj⟩ := gradient_operator P (mul_nonneg hD (Real.sqrt_nonneg T))
    (by intro u; simp only [hp]; exact hG T hT u)
  refine ⟨P,J,R,hP.trans (mul_le_mul_of_nonneg_right ?_ hT.le),fun u => (hJ u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg T))
      (norm_nonneg u)),hR.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg T)),
      fun u p => ⟨hp u p,hj u p,hr u p⟩⟩
  all_goals unfold B; linarith

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
