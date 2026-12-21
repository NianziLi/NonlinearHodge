import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalRicci

/-!
# Change of holomorphic frames and the Chern class

An isomorphism is given by its nowhere-zero holomorphic coefficients
on all cross intersections. Neither the covers nor the metrics are
assumed to agree. First change the frames of the same metric, then
apply metric transgression on the target cover.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Coupling.Global Subfibrations
open scoped Manifold ContDiff ComplexConjugate

variable {B M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace M] [ChartedSpace B M]

omit [IsScalarTower ℝ ℂ B] in
theorem Regular.inv {f : M → ℂ} {x : M} (hf : Regular (B := B) f x) (hx : f x ≠ 0) :
    Regular (B := B) f⁻¹ x := by
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (f x) := contDiffAt_id.inv hx
  have hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ f⁻¹ x :=
    (contMDiffAt_iff_contDiffAt.mpr hi).comp x hf.1
  have he : f * f⁻¹ =ᶠ[𝓝 x] fun _ => 1 :=
    (hf.1.continuousAt.eventually_ne hx).mono fun _ h => mul_inv_cancel₀ h
  have dz (v : B) : f x * D B ℂ f⁻¹ x v + (f x)⁻¹ * D B ℂ f x v = 0 := by
    have d := he.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,ℂ))
    rw [((hf.1.mdifferentiableAt (by simp)).hasMFDerivAt.mul
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv,mfderiv_const] at d
    exact DFunLike.congr_fun d v
  refine ⟨hg,fun v => mul_left_cancel₀ hx ?_⟩
  have h := dz (I • v)
  rw [hf.2] at h
  linear_combination h - I * dz v

omit [IsScalarTower ℝ ℂ B] in
private theorem norm_square {f : M → ℂ} {x : M} (hf : Regular (B := B) f x) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (fun y => ‖f y‖ ^ 2) x := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
    simp_rw [Complex.sq_norm,Complex.normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  exact h.contMDiff.contMDiffAt.comp x hf.1

namespace Atlas

variable {K L : Atlas B M}

/-- u i j is the coefficient of the image of the j-th L frame
in the i-th K frame. -/
structure FrameIso (L K : Atlas B M) where
  u : M → M → M → ℂ
  regular : ∀ i j x, x ∈ K.U i → x ∈ L.U j → Regular (B := B) (u i j) x
  ne : ∀ i j x, x ∈ K.U i → x ∈ L.U j → u i j x ≠ 0
  left : ∀ i j k x, x ∈ K.U i → x ∈ K.U j → x ∈ L.U k →
    K.g i j x * u j k x = u i k x
  right : ∀ i j k x, x ∈ K.U i → x ∈ L.U j → x ∈ L.U k →
    u i j x * L.g j k x = u i k x

variable (r : M → M) (U : M → Set M) (a : M → M → ℂ) (h : M → M → ℝ)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, i ∈ U i)
    (hs : ∀ i, U i ⊆ K.U (r i))
    (hr : ∀ i x, x ∈ U i → Regular (B := B) (a i) x)
    (hn : ∀ i x, x ∈ U i → a i x ≠ 0)
    (hp : ∀ i x, x ∈ U i → 0 < h i x)
    (hd : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (h i) x)
    (hm : ∀ i x, x ∈ U i → h i x = K.h (r i) x * ‖a i x‖ ^ 2)

private def reframe : Atlas B M where
  U := U
  opened := ho
  center := hc
  g i j := (a i)⁻¹ * K.g (r i) (r j) * a j
  reg i j x hi hj :=
    (((hr i x hi).inv (hn i x hi)).mul (K.reg _ _ _ (hs i hi) (hs j hj))).mul (hr j x hj)
  diag i x hi := by
    simp only [Pi.mul_apply,Pi.inv_apply,K.diag _ _ (hs i hi),mul_one,inv_mul_cancel₀ (hn i x hi)]
  cocycle i j k x hi hj hk := by
    simp only [Pi.mul_apply,Pi.inv_apply]
    rw [← K.cocycle _ _ _ _ (hs i hi) (hs j hj) (hs k hk)]
    field_simp [hn i x hi,hn j x hj]
  h := h
  pos := hp
  smooth := hd
  metric i j x hi hj := by
    rw [hm i x hi,hm j x hj,K.metric _ _ _ (hs i hi) (hs j hj)]
    simp only [Pi.mul_apply,Pi.inv_apply,norm_mul,norm_inv]
    field_simp [(norm_ne_zero_iff.mpr (hn i x hi))]

namespace FrameIso

variable (e : FrameIso L K)

def norm (j x : M) := K.h x x * ‖e.u x j x‖ ^ 2

theorem norm_eq {i j x : M} (hi : x ∈ K.U i) (hj : x ∈ L.U j) :
    e.norm j x = K.h i x * ‖e.u i j x‖ ^ 2 := by
  rw [norm,K.metric _ _ _ hi (K.center x),← e.left _ _ _ _ hi (K.center x) hj,norm_mul,mul_pow]
  ring

def transport : Atlas B M where
  U := L.U
  opened := L.opened
  center := L.center
  g := L.g
  reg := L.reg
  diag := L.diag
  cocycle := L.cocycle
  h := e.norm
  pos j x hj := mul_pos (K.pos _ _ (K.center _))
    (pow_pos (norm_pos_iff.mpr (e.ne _ _ _ (K.center x) hj)) _)
  smooth j x hj := by
    have hd := (K.smooth x x (K.center x)).mul (norm_square (e.regular x j x (K.center x) hj))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(K.opened x).mem_nhds (K.center x),(L.opened j).mem_nhds hj]
      with y hy hy'
    exact e.norm_eq hy hy'
  metric i j x hi hj := by
    rw [norm,norm,← e.right x i j x (K.center x) hi hj,norm_mul,mul_pow,mul_assoc]


variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 M]

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 M] in
private theorem extend_frame (x t : M) (ht : t ∈ K.U x ∩ L.U x) (hne : t ≠ x) :
    ∃ A : Atlas B M, A.h x = K.h x ∧ x ∈ A.U t ∧ A.h t = e.transport.h x := by
  classical
  let V := K.U x ∩ L.U x
  let r : M → M := fun i => if i = t then x else i
  let U := fun i => if i = t then V else K.U i
  let a : M → M → ℂ := fun i => if i = t then e.u x x else 1
  let h := fun i => if i = t then e.transport.h x else K.h i
  have ho (i : M) : IsOpen (U i) := by
    dsimp only [U]
    split
    · exact (K.opened x).inter (L.opened x)
    · exact K.opened i
  have hc (i : M) : i ∈ U i := by
    by_cases hi : i = t
    · subst i; simpa only [U,ite_true] using ht
    · simpa only [U,ite_eq_right hi] using K.center i
  have hs (i : M) : U i ⊆ K.U (r i) := by
    by_cases hi : i = t
    · simp only [U,r,ite_eq_left hi]
      exact Set.inter_subset_left
    · simp [U,r,hi]
  have hr (i y : M) (hy : y ∈ U i) : Regular (B := B) (a i) y := by
    by_cases hi : i = t
    · simp only [a,ite_eq_left hi]
      simp only [U,ite_eq_left hi] at hy
      exact e.regular x x y hy.1 hy.2
    · simp only [a,ite_eq_right hi]
      simpa only [pow_zero] using (K.reg (r i) (r i) y (hs i hy) (hs i hy)).pow 0
  have hn (i y : M) (hy : y ∈ U i) : a i y ≠ 0 := by
    by_cases hi : i = t
    · simp only [a,ite_eq_left hi]
      simp only [U,ite_eq_left hi] at hy
      exact e.ne x x y hy.1 hy.2
    · simp [a,hi]
  have hp (i y : M) (hy : y ∈ U i) : 0 < h i y := by
    by_cases hi : i = t
    · simp only [h,ite_eq_left hi]
      simp only [U,ite_eq_left hi] at hy
      exact e.transport.pos x y hy.2
    · simp only [h,ite_eq_right hi]
      simp only [U,ite_eq_right hi] at hy
      exact K.pos i y hy
  have hd (i y : M) (hy : y ∈ U i) :
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (h i) y := by
    by_cases hi : i = t
    · simp only [h,ite_eq_left hi]
      simp only [U,ite_eq_left hi] at hy
      exact e.transport.smooth x y hy.2
    · simp only [h,ite_eq_right hi]
      simp only [U,ite_eq_right hi] at hy
      exact K.smooth i y hy
  have hm (i y : M) (hy : y ∈ U i) : h i y = K.h (r i) y * ‖a i y‖ ^ 2 := by
    by_cases hi : i = t
    · simp only [h,r,a,ite_eq_left hi]
      simp only [U,ite_eq_left hi] at hy
      exact e.norm_eq hy.1 hy.2
    · simp [h,r,a,hi]
  refine ⟨reframe r U a h ho hc hs hr hn hp hd hm,?_,?_,?_⟩
  · exact ite_eq_right hne.symm
  · change x ∈ U t
    simpa only [U,ite_true] using (show x ∈ V from ⟨K.center x,L.center x⟩)
  · exact ite_eq_left rfl

theorem transport_c₁ : e.transport.c₁ = K.c₁ := by
  funext x
  change val e.transport.c₁ x = val K.c₁ x
  rcases subsingleton_or_nontrivial B with hs|hn
  · ext v
    exact ((val e.transport.c₁ x).map_coord_zero 0 (Subsingleton.elim _ _)).trans
      ((val K.c₁ x).map_coord_zero 0 (Subsingleton.elim _ _)).symm
  let c := chartAt B x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hm : c.symm (c x) ∈ K.U x ∩ L.U x := by
    rw [c.left_inv hx]
    exact ⟨K.center _, L.center _⟩
  have ht : ∀ᶠ y in 𝓝[≠] (c x), c.symm y ∈ K.U x ∩ L.U x ∧ c.symm y ≠ x := by
    have he := (c.symm.continuousAt (c.map_source hx)).eventually
      (((K.opened x).inter (L.opened x)).eventually_mem hm)
    filter_upwards [mem_nhdsWithin_of_mem_nhds he,
      mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds (c.map_source hx)),
      self_mem_nhdsWithin] with y hy hy' hn'
    exact ⟨hy,fun h => hn' ((c.right_inv hy').symm.trans (congrArg c h))⟩
  obtain ⟨y,hy,hne⟩ := ht.exists
  obtain ⟨A,h₁,h₂,h₃⟩ := e.extend_frame _ _ hy hne
  apply two_ext
  intro v w
  have hu : e.transport.logWeight x = A.logWeight (c.symm y) := by rw [logWeight,logWeight,h₃]
  have hv : A.logWeight x = K.logWeight x := by rw [logWeight,logWeight,h₁]
  have z := (A.c₁_eq_ddc h₂ v w).symm.trans (A.c₁_eq_ddc (A.center x) v w)
  rw [← hu,hv] at z
  exact (e.transport.c₁_eq_ddc (e.transport.center x) v w).trans
    (z.trans (K.c₁_eq_ddc (K.center x) v w).symm)

include e in
theorem c₁_exact : ExactTwo (L.c₁ - K.c₁) := by
  rw [← e.transport_c₁]
  exact L.c₁_metric_exact e.transport rfl rfl

end FrameIso
end Atlas
end NonlinearBKNMorphism.Bochner.Line
