import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatKernelFamilies
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenPotential

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A fixed envelope with a smooth family of bounded continuous factors
for simultaneous translations of the two spatial variables. -/
def TranslatedKernel (H : ℝ → E → ℝ) (R : ℝ → E → E → G) : Prop :=
  ∃ U : E → (LagDomain E →ᵇ G), ContDiff ℝ ∞ U ∧
    ∀ (a : E) (s : ℝ) (hs : 0 < s) (x y : E),
      R s (x+a) (y+a) = H s (x-y) • U a ⟨(s,x,y),hs⟩

def gaussianBody (D s : ℝ) (z : E) : ℝ := kernel (D^2*s) z

def gaussianEdge (D s : ℝ) (z : E) : ℝ := kernel (D^2*s) z / Real.sqrt s

omit [FiniteDimensional ℝ E] in
private theorem lagVariables :
    let t := fun p : LagDomain E => p.val.1
    let z := fun p : LagDomain E => p.val.2.1 - p.val.2.2
    SmoothBoundedFamily (fun _ : E => fun p => lagScale (t p) (z p)) ∧
      SmoothBoundedFamily (fun _ : E => fun p => lagVector (t p) (z p)) := by
  let t := fun p : LagDomain E => p.val.1
  let z := fun p : LagDomain E => p.val.2.1 - p.val.2.2
  have ht : Continuous t := continuous_subtype_val.fst
  have hz : Continuous z := continuous_subtype_val.snd.fst.sub continuous_subtype_val.snd.snd
  have hp (p : LagDomain E) : 0 < Real.sqrt (t p) + ‖z p‖ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr p.property) (norm_nonneg _)
  have he (p : LagDomain E) : lagScale (t p) (z p) + ‖lagVector (t p) (z p)‖ = 1 :=
    lagScale_norm_lagVector p.property _
  have hn (p : LagDomain E) : 0 ≤ lagScale (t p) (z p) :=
    div_nonneg (Real.sqrt_nonneg _) (hp p).le
  constructor
  · refine SmoothBoundedFamily.fixed _ (ht.sqrt.div (ht.sqrt.add hz.norm)
      (fun p => (hp p).ne')) (C:=1) ?_
    intro p
    rw [Real.norm_of_nonneg (hn p)]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (he p)
  · refine SmoothBoundedFamily.fixed _ (((ht.sqrt.add hz.norm).inv₀
      (fun p => (hp p).ne')).smul hz) (C:=1) ?_
    exact fun p => (le_add_of_nonneg_left (hn p)).trans_eq (he p)

theorem translatedKernels (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hA : ContDiff ℝ ∞ (fun x => (A x).toContinuousLinearMap))
    (hP : ContDiff ℝ ∞ (fun x => (A x).symm.toContinuousLinearMap))
    (hJ : ContDiff ℝ ∞ (weight A))
    (heA : ∃ c : E ≃L[ℝ] E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → A x = c)
    (hb : ContDiff ℝ ∞ b) (heb : ∃ c : E, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → b x = c) :
    TranslatedKernel (gaussianBody (2*L)) (frozen A) ∧
    TranslatedKernel (gaussianEdge (2*L)) (frozenGradient A) ∧
    TranslatedKernel (gaussianEdge (2*L)) (defect e A b) := by
  obtain ⟨c,T,hT⟩ := heA
  let t := fun p : LagDomain E => p.val.1
  let x := fun p : LagDomain E => p.val.2.1
  let y := fun p : LagDomain E => p.val.2.2
  let z := fun p => x p - y p
  let d := fun p => Real.sqrt (t p) + ‖z p‖
  let τ := fun (_ : E) (p : LagDomain E) => lagScale (t p) (z p)
  let q := fun (_ : E) (p : LagDomain E) => lagVector (t p) (z p)
  let P := fun (a : E) p => (A (y p+a)).symm.toContinuousLinearMap
  have ht : Continuous t := continuous_subtype_val.fst
  have hx : Continuous x := continuous_subtype_val.snd.fst
  have hy : Continuous y := continuous_subtype_val.snd.snd
  have hd : Continuous d := ht.sqrt.add (hx.sub hy).norm
  have hp (p : LagDomain E) : 0 < d p :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr p.property) (norm_nonneg _)
  have he : ∃ c' : E →L[ℝ] E, ∃ T' : ℝ, ∀ x, T' ≤ ‖x‖ → (A x).toContinuousLinearMap = c' :=
    ⟨c.toContinuousLinearMap,T,fun x hx => by rw [hT x hx]⟩
  have he' : ∃ c' : E →L[ℝ] E, ∃ T' : ℝ, ∀ x, T' ≤ ‖x‖ → (A x).symm.toContinuousLinearMap = c' :=
    ⟨c.symm.toContinuousLinearMap,T,fun x hx => by rw [hT x hx]⟩
  have he'' : ∃ C : ℝ, ∃ T' : ℝ, ∀ x, T' ≤ ‖x‖ → weight A x = C :=
    ⟨|c.symm.toContinuousLinearMap.det|,T,fun x hx => by rw [weight,hT x hx]⟩
  have h₁ : SmoothBoundedFamily P := smoothTranslation _ hP he' hy
  have h₂ := smoothTranslation _ hA he hx
  have h₃ := smoothDifference _ hA he hx hy hd hp
    (fun p => le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have h₄ := smoothTranslation _ hJ he'' hy
  have h₅ := smoothTranslation _ hb heb hx
  have hτ : SmoothBoundedFamily τ := (lagVariables (E:=E)).1
  have hq : SmoothBoundedFamily q := (lagVariables (E:=E)).2
  have hle (a : E) (p : LagDomain E) : ‖q a p‖ ≤ L * ‖P a p (q a p)‖ := by
    have hh := (A (y p+a)).toContinuousLinearMap.le_opNorm ((A (y p+a)).symm (q a p))
    rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _))
  have heq (a : E) (p : LagDomain E) : τ a p + ‖q a p‖ = 1 :=
    lagScale_norm_lagVector p.property _
  have hH := SmoothBoundedFamily.normalized hL h₁ hτ hq hle heq
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hD : 0 < 2*L := by positivity
  have hph (a : E) {s : ℝ} (hs : 0 < s) (u v : E) :
      0 < phase (2*L) (A (v+a)).symm.toContinuousLinearMap
        (lagScale s (u+a-(v+a))) (lagVector s (u+a-(v+a))) := by
    rw [add_sub_add_right_eq_sub]
    exact phase_positive hL _ _ _ (hle a ⟨(s,u,v),hs⟩) (heq a ⟨(s,u,v),hs⟩)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨U,hU,hu⟩ := SmoothBoundedFamily.valueCoeff (2*L) hτ h₄ hH
    refine ⟨U,hU,?_⟩
    intro a s hs u v
    rw [hu,frozen_normalized A _ hD hs _ _ (hph a hs u v),add_sub_add_right_eq_sub]
    rfl
  · obtain ⟨U,hU,hu⟩ := SmoothBoundedFamily.gradientCoeff (2*L) h₁ hτ hq h₄ hH
    refine ⟨U,hU,?_⟩
    intro a s hs u v
    rw [hu,frozenGradient,gradient_normalized A _ hD hs _ _ (hph a hs u v),
      add_sub_add_right_eq_sub]
    rfl
  · obtain ⟨U,hU,hu⟩ := SmoothBoundedFamily.residual e (2*L) h₁ hτ hq h₂ h₃ h₄ h₅ hH
    refine ⟨U,hU,?_⟩
    intro a s hs u v
    rw [hu,defect_normalized e A b _ hD hs _ _ (hph a hs u v),add_sub_add_right_eq_sub]
    rfl
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
