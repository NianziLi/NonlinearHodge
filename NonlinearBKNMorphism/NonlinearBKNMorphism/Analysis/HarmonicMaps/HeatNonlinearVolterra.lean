import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraOperators
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatNonlinearCorrection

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


section Evaluation

variable {S Y Z : Type*} [TopologicalSpace S] [Nonempty S]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z]

omit [NormedSpace ℝ F] in
/-- A pointwise nonlinearity on two bounded balls defines a locally
Lipschitz map of bounded continuous sections. Only values on the given
balls are specified. -/
theorem boundedEvaluation (N : S → Y → Z → F) {r M L : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hM : ∀ s, ‖N s 0 0‖ ≤ M)
    (hc : Continuous (fun p : S × Y × Z => N p.1 p.2.1 p.2.2))
    (hn : ∀ s y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖N s y z - N s y' z'‖ ≤ L * (‖y-y'‖ + ‖z-z'‖)) :
    ∃ G : (S →ᵇ Y) → (S →ᵇ Z) → (S →ᵇ F), ‖G 0 0‖ ≤ M ∧
      (∀ y z, ‖y‖ ≤ r → ‖z‖ ≤ r → ∀ s, G y z s = N s (y s) (z s)) ∧
      ∀ y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
        ‖G y z - G y' z'‖ ≤ L * (‖y-y'‖ + ‖z-z'‖) := by
  have he (y : S →ᵇ Y) (z : S →ᵇ Z) : ∃ u : S →ᵇ F,
      ‖y‖ ≤ r → ‖z‖ ≤ r → ∀ s, u s = N s (y s) (z s) := by
    by_cases h : ‖y‖ ≤ r ∧ ‖z‖ ≤ r
    · have hh : Continuous (fun s => N s (y s) (z s)) :=
        hc.comp (continuous_id.prodMk (y.continuous.prodMk z.continuous))
      have hb (s : S) : ‖N s (y s) (z s)‖ ≤ L * (r+r) + M := by
        have h₁ := (y.norm_coe_le_norm s).trans h.1
        have h₂ := (z.norm_coe_le_norm s).trans h.2
        have h₃ := hn s _ 0 _ 0 h₁ (by simpa using hr.le) h₂ (by simpa using hr.le)
        rw [sub_zero,sub_zero] at h₃
        exact (norm_le_norm_sub_add _ (N s 0 0)).trans (add_le_add
          (h₃.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hL)) (hM s))
      exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hh _ hb,fun _ _ _ => rfl⟩
    · exact ⟨0,fun hy hz => False.elim (h ⟨hy,hz⟩)⟩
  choose G hG using he
  refine ⟨G,?_,hG,?_⟩
  · apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro s
    rw [hG 0 0 (by simpa using hr.le) (by simpa using hr.le)]
    exact hM s
  · intro y y' z z' hy hy' hz hz'
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro s
    change ‖G y z s - G y' z' s‖ ≤ _
    rw [hG y z hy hz,hG y' z' hy' hz']
    exact (hn s _ _ _ _ ((y.norm_coe_le_norm _).trans hy) ((y'.norm_coe_le_norm _).trans hy')
      ((z.norm_coe_le_norm _).trans hz) ((z'.norm_coe_le_norm _).trans hz')).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((y-y').norm_coe_le_norm s)
        ((z-z').norm_coe_le_norm s)) hL)

end Evaluation


/-- Source equation for the frozen potential and its actual spatial
Fréchet derivative. -/
def FrozenSourceEquation (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) (N : ℝ × E → F → (E →L[ℝ] F) → F)
    (T : ℝ) (u : (ℝ × E) →ᵇ F) : Prop :=
  let w := volterra (frozen A) T u
  ∀ p : ℝ × E, u p + volterra (defect e A b) T u p =
    N p (w p) (fderiv ℝ (fun x => w (p.1,x)) p.2)

/-- Solve the locally Lipschitz nonlinear correction equation on
bounded continuous sources, for one common interval of positive times. -/
theorem nonlinearVolterra [CompleteSpace F] (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b)
    (N : ℝ × E → F → (E →L[ℝ] F) → F) {r M K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hM : ∀ p, ‖N p 0 0‖ ≤ M)
    (hN : Continuous (fun p : (ℝ × E) × F × (E →L[ℝ] F) => N p.1 p.2.1 p.2.2))
    (hn : ∀ p y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖N p y z - N p y' z'‖ ≤ K * (‖y-y'‖ + ‖z-z'‖)) :
    ∃ T₀ C : ℝ, 0 < T₀ ∧ 0 ≤ C ∧ ∀ T, 0 < T → T ≤ T₀ →
      ∃ u : (ℝ × E) →ᵇ F, ‖u‖ < 2*M+1 ∧ FrozenSourceEquation e A b N T u ∧
        (∀ v : (ℝ × E) →ᵇ F, ‖v‖ ≤ 2*M+1 → FrozenSourceEquation e A b N T v → v = u) ∧
        let w := volterra (frozen A) T u
        let dw := fun p : ℝ × E => fderiv ℝ (fun x => w (p.1,x)) p.2
        Continuous w ∧ Continuous dw ∧ ∀ p : ℝ × E,
          (p.1 ≤ 0 → w p = 0) ∧ HasFDerivAt (fun x => w (p.1,x)) (dw p) p.2 ∧
          ‖w p‖ < r ∧ ‖dw p‖ < r ∧
          ‖w p‖ ≤ C*T*‖u‖ ∧ ‖dw p‖ ≤ C*Real.sqrt T*‖u‖ := by
  obtain ⟨C,hC,hOp⟩ := frozenVolterraOperators (F := F) e A b hL ha hi hl hb hc
  obtain ⟨G,hG,hGe,hGl⟩ := boundedEvaluation N hr hK hM hN hn
  obtain ⟨T₀,h₀,h⟩ := correction_window C K M (half_pos hr)
  refine ⟨T₀,C,h₀,hC,?_⟩
  intro T hT hT'
  obtain ⟨P,D,R,hP,hD,hR,hE⟩ := hOp T hT
  obtain ⟨hp,hd,he⟩ := h T hT hT'
  let H := fun u => G (P u) (D u) - R u
  have hH : ‖H 0‖ ≤ M := by simpa [H] using hG
  have h₁ (u : (ℝ × E) →ᵇ F) : ‖P u‖ ≤ C*T*‖u‖ :=
    (P.le_opNorm u).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have h₂ (u : (ℝ × E) →ᵇ F) (hu : ‖u‖ ≤ 2*M+1) : ‖P u‖ < r ∧ ‖D u‖ < r :=
    ⟨(h₁ u).trans_lt ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C*T)).trans_lt
       (hp.trans_lt (half_lt_self hr))),
     (hD u).trans_lt ((mul_le_mul_of_nonneg_left hu
       (by positivity : 0 ≤ C*Real.sqrt T)).trans_lt (hd.trans_lt (half_lt_self hr)))⟩
  have hLip : ∀ x y, ‖x‖ ≤ 2*M+1 → ‖y‖ ≤ 2*M+1 → ‖H x - H y‖ ≤ ‖x-y‖/2 := by
    intro x y hx hy
    obtain ⟨px,dx⟩ := h₂ x hx
    obtain ⟨py,dy⟩ := h₂ y hy
    have hh := hGl _ _ _ _ px.le py.le dx.le dy.le
    rw [← map_sub,← map_sub] at hh
    unfold H
    rw [sub_sub_sub_comm,← map_sub]
    have hR' := (R.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    refine (norm_sub_le _ _).trans ((add_le_add (hh.trans
      (mul_le_mul_of_nonneg_left (add_le_add (h₁ _) (hD _)) hK)) hR').trans ?_)
    linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (x-y))]
  have h₃ (u : (ℝ × E) →ᵇ F) : (⇑(P u)) = volterra (frozen A) T u :=
    funext fun p => (hE u p).1
  have h₄ (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      HasFDerivAt (fun x => volterra (frozen A) T u (p.1,x)) (D u p) p.2 := by
    have h' := (hE u p).2.1
    rw [h₃] at h'
    exact h'
  have hiff (u : (ℝ × E) →ᵇ F) (hu : ‖u‖ ≤ 2*M+1) :
      u = H u ↔ FrozenSourceEquation e A b N T u := by
    obtain ⟨hs,ht⟩ := h₂ u hu
    unfold H
    rw [eq_sub_iff_add_eq]
    constructor
    · intro h' p
      have hp' := congrArg (fun g : (ℝ × E) →ᵇ F => g p) h'
      change u p + R u p = G (P u) (D u) p at hp'
      rw [(hE u p).2.2,hGe _ _ hs.le ht.le p,(hE u p).1] at hp'
      simpa only [(h₄ u p).fderiv] using hp'
    · intro h'
      apply BoundedContinuousFunction.ext
      intro p
      change u p + R u p = G (P u) (D u) p
      rw [(hE u p).2.2,hGe _ _ hs.le ht.le p,(hE u p).1]
      simpa only [(h₄ u p).fderiv] using h' p
  obtain ⟨u,hu,hfix,huniq⟩ := correction_fixedPoint H hH hLip
  refine ⟨u,hu,(hiff u hu.le).mp hfix,fun v hv hv' => huniq v hv ((hiff v hv).mpr hv'),
    (h₃ u) ▸ (P u).continuous,?_,?_⟩
  · have hd' : (fun p : ℝ × E => fderiv ℝ (fun x => volterra (frozen A) T u (p.1,x)) p.2)
        = ⇑(D u) := funext fun p => (h₄ u p).fderiv
    rw [hd']
    exact (D u).continuous
  · intro p
    obtain ⟨hy,hz⟩ := h₂ u hu.le
    have hw := (h₄ u p).fderiv
    simp only [hw]
    refine ⟨volterra_zero (frozen A) T,h₄ u p,?_,((D u).norm_coe_le_norm p).trans_lt hz,
      ?_,((D u).norm_coe_le_norm p).trans (hD u)⟩
    · rw [← (hE u p).1]
      exact ((P u).norm_coe_le_norm p).trans_lt hy
    · rw [← (hE u p).1]
      exact ((P u).norm_coe_le_norm p).trans (h₁ u)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
