import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraIntegral
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraEnvelope

noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

abbrev LagDomain (E : Type*) := {p : ℝ × E × E // 0 < p.1}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G F J : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup J] [NormedSpace ℝ J]

def weightedKernel (H : ℝ → E → ℝ) (Y : LagDomain E →ᵇ G)
    (s : ℝ) (x y : E) : G :=
  if hs : 0 < s then H s (x-y) • Y ⟨(s,x,y),hs⟩ else 0


omit [InnerProductSpace ℝ E] in
private theorem weightedKernel_cont (H : ℝ → E → ℝ)
    (hc : ∀ {s : ℝ}, 0 < s → ∀ z, ContinuousAt (fun p : ℝ × E => H p.1 p.2) (s,z))
    (Y : LagDomain E →ᵇ G) {s : ℝ} (hs : 0 < s) (x y : E) :
    ContinuousAt (fun p : ℝ × E × E => weightedKernel H Y p.1 p.2.1 p.2.2) (s,x,y) := by
  let U : Set (ℝ × E × E) := {p | 0 < p.1}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_fst
  have h : ContinuousOn (fun p : ℝ × E × E => weightedKernel H Y p.1 p.2.1 p.2.2) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hv : Continuous (fun p : LagDomain E => H p.val.1 (p.val.2.1 - p.val.2.2)) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      exact (hc p.property _).comp
        (f := fun a : LagDomain E => (a.val.1,a.val.2.1 - a.val.2.2))
        (continuous_subtype_val.fst.prodMk
          (continuous_subtype_val.snd.fst.sub continuous_subtype_val.snd.snd)).continuousAt
    refine (hv.smul Y.continuous).congr ?_
    intro p
    change H p.val.1 (p.val.2.1 - p.val.2.2) • Y p =
      weightedKernel H Y p.val.1 p.val.2.1 p.val.2.2
    rw [weightedKernel,dite_eq_left (show 0 < p.val.1 from p.property)]
  exact h.continuousAt (ho.mem_nhds hs)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A scalar envelope controls the bilinear operator on bounded continuous
kernel parameters and bounded continuous space-time functions. -/
theorem weightedOperator (B : G →L[ℝ] F →L[ℝ] J) (hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖)
    (H : ℝ → E → ℝ) (Ph : ℝ → ℝ) (hH : Envelope H Ph)
    (hc : ∀ {s : ℝ}, 0 < s → ∀ z, ContinuousAt (fun p : ℝ × E => H p.1 p.2) (s,z))
    (hn : ∀ {s : ℝ}, 0 < s → ∀ z, 0 ≤ H s z) {T : ℝ} (hT : 0 < T) :
    ∃ V : (LagDomain E →ᵇ G) →L[ℝ] ((ℝ × E) →ᵇ F) →L[ℝ] ((ℝ × E) →ᵇ J),
      (∀ Y u p, V Y u p = volterraB B (weightedKernel H Y) T u p) ∧ ‖V‖ ≤ Ph T := by
  let R := fun (Y : LagDomain E →ᵇ G) => weightedKernel H Y
  let K := fun (Y : LagDomain E →ᵇ G) s z => H s z * ‖Y‖
  have hR := weightedKernel_cont (G := G) H hc
  have hS (Y : LagDomain E →ᵇ G) {s : ℝ} (hs : 0 < s) :
      Integrable (K Y s) := (hH.1 hs).mul_const ‖Y‖
  have hI (Y : LagDomain E →ᵇ G) :
      IntegrableOn (fun s => ∫ z, K Y s z) (Ioo 0 T) := by
    simp only [K,integral_mul_const]
    exact (hH.2 hT).1.integrable.mul_const _
  have hb (Y : LagDomain E →ᵇ G) {s : ℝ} (hs : 0 < s) (x z : E) :
      ‖R Y s x (x-z)‖ ≤ K Y s z := by
    simp only [R,K,weightedKernel,dite_eq_left hs,sub_sub_cancel,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (hn hs z)]
    exact mul_le_mul_of_nonneg_left (Y.norm_coe_le_norm _) (hn hs z)
  have hP : 0 ≤ Ph T := by
    refine le_trans ?_ (hH.2 hT).2
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integral_nonneg (hn hs.1)
  have bound (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) :=
    volterraB_bound B hB (R Y) T (K Y) (hR Y) (hI Y) (hS Y) (hb Y)
      u.continuous (fun p => u.norm_coe_le_norm p)
  have bound' (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :
      ‖volterraB B (R Y) T u p‖ ≤ Ph T * ‖Y‖ * ‖u‖ := by
    refine (bound Y u).2 p |>.trans ?_
    simp only [K,integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hH.2 hT).2 (norm_nonneg Y)) (norm_nonneg u)
  let V := fun (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) =>
    BoundedContinuousFunction.ofNormedAddCommGroup (volterraB B (R Y) T u)
      (bound Y u).1 (Ph T * ‖Y‖ * ‖u‖) (bound' Y u)
  have iv (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) (p : ℝ × E) :=
    volterraB_time_integrable B hB (R Y) T (K Y) (hR Y) (hI Y) (hS Y) (hb Y)
      u.continuous (fun p => u.norm_coe_le_norm p) p
  have ix (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) {s : ℝ} (hs : 0 < s) (p : ℝ × E) :=
    volterraB_spatial_integrable B hB (R Y) (K Y) (hR Y) (hS Y) (hb Y)
      u.continuous (fun p => u.norm_coe_le_norm p) hs p
  have addL (X Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) :
      V (X+Y) u = V X u + V Y u := by
    ext p
    change volterraB B (R (X+Y)) T u p = volterraB B (R X) T u p + volterraB B (R Y) T u p
    refine Eq.trans ?_ (integral_add (iv X u p) (iv Y u p))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hp : s < p.1
    · simp only [hp,ite_true]
      refine Eq.trans ?_ (integral_add (ix X u hs.1 p) (ix Y u hs.1 p))
      apply integral_congr_ae
      filter_upwards with z
      simp only [R,weightedKernel,dite_eq_left hs.1,smul_add,
        map_add,add_apply]
    · simp [hp]
  have smulL (a : ℝ) (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) :
      V (a • Y) u = a • V Y u := by
    ext p
    change volterraB B (R (a • Y)) T u p = a • volterraB B (R Y) T u p
    unfold volterraB
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hp : s < p.1
    · simp only [hp,ite_true, R, weightedKernel,dite_eq_left hs.1,
        smul_comm (H s _) a,map_smul,smul_apply,integral_smul]
    · simp [hp]
  have addR (Y : LagDomain E →ᵇ G) (u v : (ℝ × E) →ᵇ F) :
      V Y (u+v) = V Y u + V Y v := by
    ext p
    change volterraB B (R Y) T (u+v) p = volterraB B (R Y) T u p + volterraB B (R Y) T v p
    refine Eq.trans ?_ (integral_add (iv Y u p) (iv Y v p))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hp : s < p.1
    · simp only [hp,ite_true,Pi.add_apply,map_add]
      exact integral_add (ix Y u hs.1 p) (ix Y v hs.1 p)
    · simp [hp]
  have smulR (a : ℝ) (Y : LagDomain E →ᵇ G) (u : (ℝ × E) →ᵇ F) :
      V Y (a • u) = a • V Y u := by
    ext p
    change volterraB B (R Y) T (a • u) p = a • volterraB B (R Y) T u p
    unfold volterraB
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hp : s < p.1
    · simp only [hp,ite_true,Pi.smul_apply,map_smul,integral_smul]
    · simp [hp]
  let L := LinearMap.mk₂ ℝ V addL smulL addR smulR
  have hl (Y u) : ‖L Y u‖ ≤ Ph T * ‖Y‖ * ‖u‖ :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr (bound' Y u)
  exact ⟨L.mkContinuous₂ (Ph T) hl,fun _ _ _ => rfl,L.mkContinuous₂_norm_le hP hl⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
