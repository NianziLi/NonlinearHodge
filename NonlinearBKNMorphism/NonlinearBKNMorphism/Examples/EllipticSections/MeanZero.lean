import NonlinearBKNMorphism.Examples.EllipticSections.Suspension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Mean-zero comoment of an elliptic suspension

The translation frame identifies fields on the torus with complex-valued
functions. The vertical differential is computed on the actual covering
plane. We normalize potentials for all Hamiltonian fields and prove the
bracket and parallelism laws. Smoothness in the base follows by recovering
potential differences from radial integrals before taking the average.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections
open Subexamples.Conic.Elliptic Complex Filter Topology Set MeasureTheory
open scoped Manifold ContDiff
variable (M : PeriodPair)

namespace Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Smooth (F : Base M → E) : Prop := ContDiff ℝ ∞ (F ∘ projection M)

def D (F : Base M → E) (y : Base M) : ℂ →L[ℝ] E :=
  fderiv ℝ (fun z ↦ F (y + projection M z)) 0

variable {M}

theorem D_projection (F : Base M → E) (s : ℂ) :
    D M F (projection M s) = fderiv ℝ (F ∘ projection M) s := by
  have he : (fun z ↦ F (projection M s + projection M z)) =
      fun z ↦ (F ∘ projection M) (s + z) := by simp
  rw [D,he,fderiv_comp_add_left]
  simp

theorem Smooth.deriv {F : Base M → E} (hf : Smooth M F) (s : ℂ) :
    HasFDerivAt (F ∘ projection M) (D M F (projection M s)) s := by
  rw [D_projection]
  exact (ContDiff.differentiable hf (by simp) s).hasFDerivAt

theorem Smooth.derivative {F : Base M → E} (hf : Smooth M F) : Smooth M (D M F) := by
  have h : Hamiltonian.D M F ∘ projection M = fderiv ℝ (F ∘ projection M) :=
    funext (D_projection F)
  rw [Smooth,h]
  exact ContDiff.fderiv_right hf (by simp)

theorem Smooth.continuous {F : Base M → E} (hf : Smooth M F) : Continuous F :=
  (QuotientAddGroup.isQuotientMap_mk (group M)).continuous_iff.mpr (ContDiff.continuous hf)

theorem Smooth.integrable {F : Base M → E} (hf : Smooth M F) :
    Integrable F (flatVolume M) :=
  hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Smooth.direction {F : Base M → E} (hf : Smooth M F) (v : ℂ) :
    Smooth M (fun y ↦ D M F y v) :=
  ContDiff.clm_apply hf.derivative contDiff_const

theorem integral_D {F : Base M → ℝ} (hf : Smooth M F) (v : ℂ) :
    ∫ y, D M F y v ∂flatVolume M = 0 := by
  let g := fun y ↦ D M F y v
  have hg : Continuous g := (hf.direction v).continuous
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let T := fun (t : ℝ) (y : Base M) ↦ y + projection M (t • v)
  have hc (t : ℝ) : Continuous (T t) := continuous_id.add continuous_const
  have hd (y : Base M) (t : ℝ) : HasDerivAt (fun x ↦ F (T x y)) (g (T t y)) t := by
    obtain ⟨s,rfl⟩ := (covering M).surjective y
    have ht : HasDerivAt (fun x : ℝ ↦ s + x • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add s
    simpa only [Function.comp_def,T,g,map_add] using
      (hf.deriv (s + t • v)).comp_hasDerivAt t ht
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := flatVolume M)
    (F := fun t y ↦ F (T t y)) (F' := fun t y ↦ g (T t y)) (bound := fun _ ↦ C)
    (x₀ := (0:ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun t ↦ (hf.continuous.comp (hc t)).aestronglyMeasurable)
    ((hf.continuous.comp (hc 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.comp (hc 0)).aestronglyMeasurable
    (Eventually.of_forall fun y t _ ↦ hC (T t y) (mem_univ _)) (integrable_const _)
    (Eventually.of_forall fun y t _ ↦ hd y t)).2
  simp only [T,integral_add_right_eq_self] at h
  exact h.unique (hasDerivAt_const _ _)

open Square (area)

structure Potential (M : PeriodPair) (X : Base M → ℂ) (F : Base M → ℝ) : Prop where
  vector : Smooth M X
  smooth : Smooth M F
  equation : ∀ y v, D M F y v = -area (X y) v

variable {X Y : Base M → ℂ} {F G : Base M → ℝ}

def normalize (M : PeriodPair) (F : Base M → ℝ) (y : Base M) : ℝ :=
  F y - ∫ z, F z ∂flatVolume M

theorem normalize_zero (hf : Smooth M F) : ∫ y, normalize M F y ∂flatVolume M = 0 := by
  unfold normalize
  rw [integral_sub hf.integrable (integrable_const _)]
  simp

theorem Potential.normalized (h : Potential M X F) : Potential M X (normalize M F) := by
  refine ⟨h.vector,ContDiff.sub h.smooth contDiff_const,?_⟩
  intro y v
  obtain ⟨s,rfl⟩ := (covering M).surjective y
  rw [D_projection,← h.equation]
  exact congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A v)
    ((h.smooth.deriv s).sub_const (∫ z, F z ∂flatVolume M)).fderiv

theorem Potential.unique (h : Potential M X F) (k : Potential M X G)
    (hf : ∫ y, F y ∂flatVolume M = 0) (hg : ∫ y, G y ∂flatVolume M = 0) :
    F = G := by
  let U := fun z ↦ F (projection M z) - G (projection M z)
  have hd (s : ℂ) : HasFDerivAt U (0 : ℂ →L[ℝ] ℝ) s := by
    have he : D M F (projection M s) = D M G (projection M s) :=
      ContinuousLinearMap.ext fun v ↦ (h.equation _ v).trans (k.equation _ v).symm
    simpa only [he,sub_self] using! (h.smooth.deriv s).sub (k.smooth.deriv s)
  have hc : (fun y ↦ F y - G y) = fun _ ↦ U 0 := by
    funext y
    obtain ⟨s,rfl⟩ := (covering M).surjective y
    exact is_const_of_fderiv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).fderiv) s 0
  have h0 : (∫ y, F y - G y ∂flatVolume M) = 0 := by
    rw [integral_sub h.smooth.integrable k.smooth.integrable,hf,hg,sub_self]
  rw [hc] at h0
  simp at h0
  exact funext fun y ↦ sub_eq_zero.mp ((congrFun hc y).trans h0)

theorem Potential.add (h : Potential M X F) (k : Potential M Y G) :
    Potential M (X + Y) (F + G) := by
  refine ⟨ContDiff.add h.vector k.vector, ContDiff.add h.smooth k.smooth, ?_⟩
  intro y v
  obtain ⟨s,rfl⟩ := (covering M).surjective y
  have he : D M (F + G) (projection M s) = D M F (projection M s) + D M G (projection M s) :=
    (D_projection _ _).trans ((h.smooth.deriv s).add (k.smooth.deriv s)).fderiv
  rw [he,add_apply,h.equation,k.equation]
  simp [area]
  ring

theorem Potential.smul (h : Potential M X F) (r : ℝ) : Potential M (r • X) (r • F) := by
  refine ⟨ContDiff.const_smul r h.vector, ContDiff.const_smul r h.smooth, ?_⟩
  intro y v
  obtain ⟨s,rfl⟩ := (covering M).surjective y
  have he : D M (r • F) (projection M s) = r • D M F (projection M s) :=
    (D_projection _ _).trans ((h.smooth.deriv s).const_smul r).fderiv
  rw [he,smul_apply,h.equation]
  simp [area,Complex.real_smul]
  ring

def areaMap : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := reCLM.smulRight imCLM - imCLM.smulRight reCLM

theorem areaMap_apply (v w : ℂ) : areaMap v w = area v w := rfl

theorem Potential.hessian (h : Potential M X F) (y : Base M) (v w : ℂ) :
    area (D M X y v) w = area (D M X y w) v := by
  obtain ⟨s,rfl⟩ := (covering M).surjective y
  have he : fderiv ℝ (F ∘ projection M) = -(areaMap ∘ (X ∘ projection M)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro u
    rw [← D_projection,h.equation]
    rfl
  have hd := (areaMap.hasFDerivAt.comp s (h.vector.deriv s)).neg
  have hs := (ContDiff.contDiffAt h.smooth (x := s)).isSymmSndFDerivAt (by simp) v w
  rw [he,hd.fderiv] at hs
  exact neg_injective hs

theorem Potential.div_free (h : Potential M X F) (y : Base M) :
    (D M X y 1).re + (D M X y I).im = 0 := by
  have he := h.hessian y 1 I
  simp [area] at he
  linarith

def bracket (M : PeriodPair) (X Y : Base M → ℂ) (y : Base M) :=
  D M Y y (X y) - D M X y (Y y)

theorem bracket_lift (s : ℂ) :
    bracket M X Y (projection M s) =
      VectorField.lieBracket ℝ (X ∘ projection M) (Y ∘ projection M) s := by
  rw [bracket,D_projection,D_projection]
  rfl

theorem Potential.bracket (h : Potential M X F) (k : Potential M Y G) :
    Potential M (bracket M X Y) (fun y ↦ area (X y) (Y y)) := by
  refine ⟨ContDiff.sub (ContDiff.clm_apply k.vector.derivative h.vector)
    (ContDiff.clm_apply h.vector.derivative k.vector),
    ContDiff.clm_apply (areaMap.contDiff.comp h.vector) k.vector,?_⟩
  intro y v
  obtain ⟨s,rfl⟩ := (covering M).surjective y
  have hd := (areaMap.hasFDerivAt.comp s (h.vector.deriv s)).clm_apply (k.vector.deriv s)
  have he : D M (fun y ↦ area (X y) (Y y)) (projection M s) v =
      area (X (projection M s)) (D M Y (projection M s) v) +
      area (D M X (projection M s) v) (Y (projection M s)) := by
    rw [D_projection]
    exact congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A v) hd.fderiv
  have skew (p q : ℂ) : area p q = -area q p := by unfold area; ring
  rw [he,skew,h.hessian,k.hessian,Hamiltonian.bracket]
  simp [area]
  ring

theorem integral_area (h : Potential M X F) (k : Potential M Y G) :
    ∫ y, area (X y) (Y y) ∂flatVolume M = 0 := by
  let U := fun (A : ℂ →L[ℝ] ℝ) y ↦ G y * A (X y)
  have hu (A : ℂ →L[ℝ] ℝ) : Smooth M (U A) :=
    ContDiff.mul k.smooth (A.contDiff.comp h.vector)
  have hd (A : ℂ →L[ℝ] ℝ) (v : ℂ) (y : Base M) :
      D M (U A) y v = G y * A (D M X y v) + A (X y) * (-area (Y y) v) := by
    obtain ⟨s,rfl⟩ := (covering M).surjective y
    have de := (k.smooth.deriv s).mul (A.hasFDerivAt.comp s (h.vector.deriv s))
    rw [D_projection,← k.equation]
    exact congrArg (fun B : ℂ →L[ℝ] ℝ ↦ B v) de.fderiv
  have he : (fun y ↦ area (X y) (Y y)) =
      fun y ↦ D M (U reCLM) y 1 + D M (U imCLM) y I := by
    funext y
    rw [hd,hd]
    simp [area]
    linear_combination -G y * h.div_free y
  rw [he,integral_add ((hu reCLM).direction 1).integrable ((hu imCLM).direction I).integrable,
    integral_D (hu reCLM),integral_D (hu imCLM),add_zero]

/-- All Hamiltonian vector fields, represented in the translation frame. -/
def fields (M : PeriodPair) : Submodule ℝ (Base M → ℂ) where
  carrier := {X | ∃ F, Potential M X F}
  zero_mem' := by
    refine ⟨fun _ ↦ 0, contDiff_const, contDiff_const, ?_⟩
    intro y v
    simp [D,area]
  add_mem' := by
    rintro X Y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.add k⟩
  smul_mem' := by
    rintro r X ⟨_,h⟩
    exact ⟨_,h.smul r⟩

def moment (X : fields M) : Base M → ℝ := normalize M X.property.choose

theorem moment_potential (X : fields M) : Potential M X.val (moment X) :=
  Potential.normalized X.property.choose_spec

theorem moment_zero (X : fields M) : ∫ y, moment X y ∂flatVolume M = 0 :=
  normalize_zero (Potential.smooth X.property.choose_spec)

def comoment (M : PeriodPair) : fields M →ₗ[ℝ] (Base M → ℝ) where
  toFun := moment
  map_add' X Y := by
    refine Potential.unique (moment_potential (X + Y))
      ((moment_potential X).add (moment_potential Y)) (moment_zero _) ?_
    simp only [Pi.add_apply]
    rw [integral_add (moment_potential X).smooth.integrable (moment_potential Y).smooth.integrable,
      moment_zero,moment_zero,add_zero]
  map_smul' r X := by
    refine Potential.unique (moment_potential (r • X))
      ((moment_potential X).smul r) (moment_zero _) ?_
    simp only [Pi.smul_apply,RingHom.id_apply]
    rw [integral_smul,moment_zero,smul_zero]

def lie (X Y : fields M) : fields M :=
  ⟨bracket M X.val Y.val, _, (moment_potential X).bracket (moment_potential Y)⟩

theorem equivariant (X Y : fields M) (y : Base M) :
    comoment M (lie X Y) y = area (X.val y) (Y.val y) := by
  have h := Potential.unique (moment_potential (lie X Y))
    ((moment_potential X).bracket (moment_potential Y)) (moment_zero _)
    (integral_area (moment_potential X) (moment_potential Y))
  exact congrFun h y

theorem Smooth.translate {U : Base M → E} (hu : Smooth M U) (b : Base M) :
    Smooth M (fun y ↦ U (y+b)) := by
  obtain ⟨s,rfl⟩ := (covering M).surjective b
  have e : (fun y ↦ U (y + projection M s)) ∘ projection M =
      (U ∘ projection M) ∘ (fun t ↦ t+s) := by funext t; simp
  rw [Smooth,e]
  exact ContDiff.comp hu (contDiff_id.add contDiff_const)

theorem Potential.translate (h : Potential M X F) (b : Base M) :
    Potential M (fun y ↦ X (y+b)) (fun y ↦ F (y+b)) := by
  refine ⟨h.vector.translate b,h.smooth.translate b,?_⟩
  intro y v
  rw [← h.equation]
  unfold D
  simp only [add_right_comm y b]

def transport (b : Base M) (X : fields M) : fields M :=
  ⟨fun y ↦ X.val (y+b), _, (moment_potential X).translate b⟩

theorem parallel (b : Base M) (X : fields M) (y : Base M) :
    comoment M (transport b X) y = comoment M X (y+b) := by
  have he := Potential.unique (moment_potential (transport b X))
    ((moment_potential X).translate b) (moment_zero _) (by
      rw [integral_add_right_eq_self,moment_zero])
  exact congrFun he y

/-- A bounded measurable choice of lifts permits parameter integration in an
ordinary normed space. No prescribed family of Hamiltonians is needed. -/
theorem bounded_lifts (M : PeriodPair) :
    ∃ (σ : Base M → ℂ) (K : Set ℂ), Measurable σ ∧ IsCompact K ∧
      (∀ y, projection M (σ y) = y) ∧ ∀ y, σ y ∈ K := by
  let A := ZSpan.fundamentalDomain M.basis
  let q : A → Base M := fun z ↦ projection M z.val
  have hb : Function.Bijective q := by
    change Function.Bijective (fun z : A ↦ (QuotientAddGroup.mk z.val : ℂ ⧸ M.lattice.toAddSubgroup))
    rw [M.lattice_eq_span_range_basis]
    have e : (fun z : A ↦ (Submodule.Quotient.mk z.val :
        ℂ ⧸ Submodule.span ℤ (range M.basis))) = (ZSpan.quotientEquiv M.basis).symm :=
      funext fun z ↦ (ZSpan.quotientEquiv.symm_apply M.basis z).symm
    exact (show Function.Bijective (fun z : A ↦ (Submodule.Quotient.mk z.val :
       ℂ ⧸ Submodule.span ℤ (range M.basis))) from by
      rw [e]; exact (ZSpan.quotientEquiv M.basis).symm.bijective)
  let _ : StandardBorelSpace A := (ZSpan.fundamentalDomain_measurableSet M.basis).standardBorel
  have hm : MeasurableEmbedding q :=
    ((covering M).continuous.measurable.comp measurable_subtype_coe).measurableEmbedding hb.1
  let e := Equiv.ofBijective q hb
  have hs : Measurable e.symm := hm.measurable_comp_iff.mp (by
    have he : q ∘ e.symm = id := funext fun y ↦ e.apply_symm_apply y
    rw [he]; exact measurable_id)
  exact ⟨fun y ↦ (e.symm y).val,closure A,measurable_subtype_coe.comp hs,
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (ZSpan.fundamentalDomain_isBounded M.basis).closure,
    fun y ↦ e.apply_symm_apply y, fun y ↦ subset_closure (e.symm y).property⟩

theorem smooth_average (H : ℂ → Base M → ℝ)
    (hh : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ H p.1 (projection M p.2))) :
    ContDiff ℝ ∞ (fun s ↦ ∫ y, H s y ∂flatVolume M) := by
  obtain ⟨σ,K,hm,hk,hσ,hs⟩ := bounded_lifts M
  let ν := (flatVolume M).map σ
  have ha : ∀ᵐ z ∂ν, z ∈ K :=
    (ae_map_iff hm.aemeasurable hk.measurableSet).mpr (Eventually.of_forall hs)
  have he : (fun s ↦ ∫ y, H s y ∂flatVolume M) =
      fun s ↦ ∫ z in K, H s (projection M z) ∂ν := by
    funext s
    have hc : Continuous (fun z ↦ H s (projection M z)) :=
      hh.continuous.comp (continuous_const.prodMk continuous_id)
    rw [Measure.restrict_eq_self_of_ae_mem ha,integral_map hm.aemeasurable hc.aestronglyMeasurable]
    simp only [hσ]
  rw [he]
  exact ContDiff.parametric_integral (f := fun s z ↦ H s (projection M z))
    (μ := ν) hk (Subset.refl K) (measure_ne_top _ _) hh

def SmoothFamily (U : ℂ → fields M) : Prop :=
  ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ (U p.1).val (projection M p.2))

/-- Recover the difference of potentials by integrating along a radial segment. -/
theorem difference (X : fields M) (z : ℂ) :
    (∫ t : ℝ in 0..1, -area (X.val (projection M (t • z))) z) =
      moment X (projection M z) - moment X 0 := by
  let f := fun t : ℝ ↦ moment X (projection M (t • z))
  let g := fun t : ℝ ↦ -area (X.val (projection M (t • z))) z
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have ht : HasDerivAt (fun x : ℝ ↦ x • z) z t := by
      simpa using (hasDerivAt_id' t).smul_const z
    unfold g
    rw [← (moment_potential X).equation]
    exact ((moment_potential X).smooth.deriv (t • z)).comp_hasDerivAt t ht
  have hc : Continuous g := by
    have hx := (moment_potential X).vector.continuous
    have hp := (covering M).continuous
    unfold g area
    fun_prop
  simpa only [f,g,one_smul,zero_smul,map_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable 0 1)

theorem smooth_family {U : ℂ → fields M} (hu : SmoothFamily U) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ comoment M (U p.1) (projection M p.2)) := by
  let W := fun s y ↦ moment (U s) y - moment (U s) 0
  have hw : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ W p.1 (projection M p.2)) := by
    let f := fun p : (ℂ × ℂ) × ℝ ↦
      -area ((U p.1.1).val (projection M (p.2 • p.1.2))) p.1.2
    have hs : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × ℝ ↦ (p.1.1,p.2 • p.1.2)) := by fun_prop
    have hf : ContDiff ℝ ∞ f :=
      (ContDiff.clm_apply (areaMap.contDiff.comp (ContDiff.comp hu hs))
        (contDiff_snd.comp contDiff_fst)).neg
    have he : (fun p : ℂ × ℂ ↦ W p.1 (projection M p.2)) =
        fun p ↦ ∫ t in (0:ℝ)..1, f (p,t) := funext fun p ↦ (difference (U p.1) p.2).symm
    rw [he]
    exact hf.parametric_intervalIntegral
  have hz (s : ℂ) : (∫ y, W s y ∂flatVolume M) = -moment (U s) 0 := by
    unfold W
    rw [integral_sub (moment_potential _).smooth.integrable (integrable_const _),moment_zero]
    simp
  have he : (fun p : ℂ × ℂ ↦ comoment M (U p.1) (projection M p.2)) =
      fun p : ℂ × ℂ ↦ W p.1 (projection M p.2) - ∫ y, W p.1 y ∂flatVolume M := by
    funext p
    rw [hz]
    change moment _ _ = _ - _ - _
    simp
  rw [he]
  exact hw.sub ((smooth_average W hw).comp contDiff_fst)

def horizontalD (H : ℂ → Base M → E) (s v : ℂ) (y : Base M) :=
  fderiv ℝ (fun t ↦ H t y) s v

def lifted (H : ℂ → Base M → E) (p : ℂ × ℂ) : E := H p.1 (projection M p.2)

variable {H : ℂ → Base M → E}

theorem h_deriv (hh : ContDiff ℝ ∞ (lifted H)) (s v z : ℂ) :
    horizontalD H s v (projection M z) = fderiv ℝ (lifted H) (s,z) (v,0) := by
  have hd : HasFDerivAt (fun t ↦ (t,z)) (ContinuousLinearMap.inl ℝ ℂ ℂ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const z s)
  have dh := (hh.differentiable (by simp) (s,z)).hasFDerivAt.comp s hd
  exact congrArg (fun A : ℂ →L[ℝ] E ↦ A v) dh.fderiv

theorem v_deriv (hh : ContDiff ℝ ∞ (lifted H)) (s w z : ℂ) :
    D M (H s) (projection M z) w = fderiv ℝ (lifted H) (s,z) (0,w) := by
  have hd : HasFDerivAt (fun t ↦ (s,t)) (ContinuousLinearMap.inr ℝ ℂ ℂ) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have dh := (hh.differentiable (by simp) (s,z)).hasFDerivAt.comp z hd
  rw [D_projection]
  exact congrArg (fun A : ℂ →L[ℝ] E ↦ A w) dh.fderiv

theorem smooth_horizontal (hh : ContDiff ℝ ∞ (lifted H)) (s v : ℂ) :
    Smooth M (horizontalD H s v) := by
  have he : horizontalD H s v ∘ projection M =
      fun z ↦ fderiv ℝ (lifted H) (s,z) (v,0) := funext fun z ↦ h_deriv hh s v z
  rw [Smooth,he]
  exact ((hh.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem mixed (hh : ContDiff ℝ ∞ (lifted H)) (s v w : ℂ) (y : Base M) :
    D M (horizontalD H s v) y w = horizontalD (fun t b ↦ D M (H t) b w) s v y := by
  obtain ⟨z,rfl⟩ := (covering M).surjective y
  let B := fderiv ℝ (lifted H)
  have hd : Differentiable ℝ B := (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have aux (u b : ℂ × ℂ) :
      fderiv ℝ (fun p ↦ B p u) (s,z) b = fderiv ℝ B (s,z) b u := by
    rw [((hd (s,z)).hasFDerivAt.clm_apply (hasFDerivAt_const u (s,z))).fderiv]
    simp
  have he₁ : lifted (fun t ↦ horizontalD H t v) = fun p ↦ B p (v,0) :=
    funext fun p ↦ h_deriv hh p.1 v p.2
  have he₂ : lifted (fun t b ↦ D M (H t) b w) = fun p ↦ B p (0,w) :=
    funext fun p ↦ v_deriv hh p.1 w p.2
  have hh₁ : ContDiff ℝ ∞ (lifted (fun t ↦ horizontalD H t v)) := by
    rw [he₁]
    exact (hh.fderiv_right (by simp)).clm_apply contDiff_const
  have hh₂ : ContDiff ℝ ∞ (lifted (fun t b ↦ D M (H t) b w)) := by
    rw [he₂]
    exact (hh.fderiv_right (by simp)).clm_apply contDiff_const
  rw [v_deriv hh₁,h_deriv hh₂,he₁,he₂,aux,aux]
  exact (hh.contDiffAt (x := (s,z))).isSymmSndFDerivAt (by simp) _ _

theorem integral_horizontal {U : ℂ → Base M → ℝ} (hu : ContDiff ℝ ∞ (lifted U))
    (hz : ∀ t, ∫ y, U t y ∂flatVolume M = 0) (s v : ℂ) :
    ∫ y, horizontalD U s v y ∂flatVolume M = 0 := by
  obtain ⟨σ,K,hm,hk,hσ,hs⟩ := bounded_lifts M
  let ν := (flatVolume M).map σ
  have ha : ∀ᵐ z ∂ν, z ∈ K :=
    (ae_map_iff hm.aemeasurable hk.measurableSet).mpr (Eventually.of_forall hs)
  let f := fun t z ↦ U t (projection M z)
  have he : (fun t ↦ ∫ z in K, f t z ∂ν) = fun _ ↦ (0:ℝ) := by
    funext t
    have hc : Continuous (f t) := hu.continuous.comp (continuous_const.prodMk continuous_id)
    rw [Measure.restrict_eq_self_of_ae_mem ha,integral_map hm.aemeasurable hc.aestronglyMeasurable]
    simpa only [f,hσ] using hz t
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ)
    (μ := ν) (f := f) (u := univ) (x₀ := s) univ_mem hk (measure_ne_top ν K)
    (Subset.refl K) ((hu.of_le (show 1 ≤ ∞ by simp)).contDiffOn)
  rw [he] at hd
  have h0 := hd.unique (hasFDerivAt_const (0:ℝ) s)
  let A := fun z ↦ fderiv ℝ (fun t ↦ f t z) s
  have hc : Continuous A := by
    have he' : A = fun z ↦ (fderiv ℝ (lifted U) (s,z)).comp
        (ContinuousLinearMap.inl ℝ ℂ ℂ) :=
      funext fun z ↦ ContinuousLinearMap.ext fun w ↦ h_deriv hu s w z
    rw [he']
    exact ((hu.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hi : Integrable A (ν.restrict K) := hc.continuousOn.integrableOn_compact hk
  have h1 : (∫ z in K, A z ∂ν) v = 0 := congrArg (fun B : ℂ →L[ℝ] ℝ ↦ B v) h0
  rw [ContinuousLinearMap.integral_apply hi,Measure.restrict_eq_self_of_ae_mem ha,
    integral_map hm.aemeasurable (hc.clm_apply continuous_const).aestronglyMeasurable] at h1
  simpa only [A,f,hσ,horizontalD] using h1

/-- The horizontal derivative of the field is Hamiltonian, with potential
the actual horizontal derivative of its normalized Hamiltonian. -/
theorem infinitesimal {U : ℂ → fields M} (hu : SmoothFamily U) (s v : ℂ) :
    ∃ Y : fields M, Y.val = horizontalD (fun t ↦ (U t).val) s v ∧
      comoment M Y = horizontalD (fun t ↦ comoment M (U t)) s v := by
  let A := fun t ↦ (U t).val
  let B := fun t ↦ comoment M (U t)
  have ha : ContDiff ℝ ∞ (lifted A) := hu
  have hb : ContDiff ℝ ∞ (lifted B) := smooth_family hu
  have hp : Potential M (horizontalD A s v) (horizontalD B s v) := by
    refine ⟨smooth_horizontal ha s v,smooth_horizontal hb s v,?_⟩
    intro y w
    rw [mixed hb]
    have he : (fun t b ↦ D M (B t) b w) = fun t b ↦ -area (A t b) w :=
      funext fun t ↦ funext fun b ↦ (moment_potential (U t)).equation b w
    rw [he]
    obtain ⟨z,rfl⟩ := (covering M).surjective y
    have hd : DifferentiableAt ℝ (fun t ↦ A t (projection M z)) s :=
      (ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    have h := ((areaMap.flip w).hasFDerivAt.comp s hd.hasFDerivAt).neg
    exact congrArg (fun R : ℂ →L[ℝ] ℝ ↦ R v) h.fderiv
  let Y : fields M := ⟨_,_,hp⟩
  exact ⟨Y,rfl,Potential.unique (moment_potential Y) hp (moment_zero Y)
    (integral_horizontal hb (fun t ↦ moment_zero (U t)) s v)⟩

variable (L : PeriodPair) (a : Base M)

/-- The transition law in horizontal frames of the suspension. -/
def Compatible (U : ℂ → fields M) : Prop :=
  ∀ (s : ℂ) (n : ℤ × ℤ), U (s + shift L n) = transport (Translations.period a n) (U s)

def globalPotential (U : ℂ → fields M) (p : Space L M a) : ℝ :=
  let z := ((spaceCover L M a).surjective p).choose
  comoment M (U z.1) (projection M z.2)

theorem global_fiber {U : ℂ → fields M} (hu : Compatible L a U) (s : ℂ) (y : Base M) :
    globalPotential L a U (fiber L M a s y) = comoment M (U s) y := by
  let p := fiber L M a s y
  let z := ((spaceCover L M a).surjective p).choose
  have he : fiber L M a z.1 (projection M z.2) = fiber L M a s y := by
    rw [fiber_quotient]
    exact ((spaceCover L M a).surjective p).choose_spec
  obtain ⟨n,hn,hy⟩ := (orbit_iff L M a _ _ _ _).mp he
  change comoment M (U z.1) (projection M z.2) = _
  rw [hn,hu,parallel]
  exact congrArg (comoment M (U s)) hy.symm

theorem global_smooth {U : ℂ → fields M} (hu : Compatible L a U) (hs : SmoothFamily U) :
    ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) ∞ (globalPotential L a U) := by
  have e : globalPotential L a U ∘ quotient L M a =
      fun p : ℂ × ℂ ↦ comoment M (U p.1) (projection M p.2) := by
    funext ⟨s,z⟩
    exact (congrArg (globalPotential L a U) (fiber_quotient L M a s z).symm).trans
      (global_fiber L a hu s _)
  have hd : ContDiff ℝ ∞ (globalPotential L a U ∘ quotient L M a) := by
    rw [e]
    exact smooth_family hs
  have hc := (QuotientAddGroup.isQuotientMap_mk (lattice L M a)).continuous_iff.mpr hd.continuous
  intro p
  refine contMDiffAt_iff.mpr ⟨hc.continuousAt,?_⟩
  let z := ((spaceCover L M a).surjective p).choose
  have hz : ContDiff ℝ ∞ (globalPotential L a U ∘ (spaceChart L M a z).symm) := by
    rw [spaceChart_symm]
    exact hd
  exact hz.contDiffWithinAt

def horizontalLift (V : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (V p.1,0)

def verticalLift (U : ℂ → fields M) (p : ℂ × ℂ) : ℂ × ℂ :=
  (0,(U p.1).val (projection M p.2))

/-- Parallelism for a varying local base vector field in the suspension charts. -/
theorem parallel_formula {U : ℂ → fields M} (hs : SmoothFamily U)
    (V : ℂ → ℂ) (s : ℂ) (hv : DifferentiableAt ℝ V s) :
    ∃ Y : fields M, ∀ z : ℂ,
      VectorField.lieBracket ℝ (horizontalLift V) (verticalLift U) (s,z) =
        (0,Y.val (projection M z)) ∧
      fderiv ℝ (lifted (fun t ↦ comoment M (U t))) (s,z) (V s,0) =
        comoment M Y (projection M z) := by
  obtain ⟨Y,hy,he⟩ := infinitesimal hs s (V s)
  refine ⟨Y, fun z ↦ ⟨?_,?_⟩⟩
  · have hd := ((hv.hasFDerivAt.comp (s,z) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).prodMk
      (hasFDerivAt_const (0:ℂ) (s,z)))
    have hu : ContDiff ℝ ∞ (lifted (fun t ↦ (U t).val)) := hs
    have hw := (hasFDerivAt_const (0:ℂ) (s,z)).prodMk
      (hu.differentiable (by simp) (s,z)).hasFDerivAt
    have dh : fderiv ℝ (horizontalLift V) (s,z) =
        ((fderiv ℝ V s).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod 0 := hd.fderiv
    have dw : fderiv ℝ (verticalLift U) (s,z) =
        (0 : (ℂ × ℂ) →L[ℝ] ℂ).prod (fderiv ℝ (lifted (fun t ↦ (U t).val)) (s,z)) := hw.fderiv
    rw [VectorField.lieBracket,dh,dw,hy,h_deriv hu]
    simp [horizontalLift,verticalLift]
  · rw [he,h_deriv (show ContDiff ℝ ∞ (lifted (fun t ↦ comoment M (U t))) from
      smooth_family hs)]

theorem global_equation {U : ℂ → fields M} (hu : Compatible L a U)
    (s : ℂ) (y : Base M) (w : ℂ) :
    D M (fun t ↦ globalPotential L a U (fiber L M a s t)) y w =
      -Square.areaForm ![(U s).val y,w] := by
  simp only [global_fiber L a hu,Square.areaForm_apply]
  exact (moment_potential (U s)).equation y w

theorem minimal_coupling (s : ℂ) (y : Base M) (v w : ℂ) :
    let T : ℂ →L[ℂ] ℂ × ℂ := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ × ℂ) (leaf L M a y) s
    ∃ F : fields M,
      (∀ z, F.val (projection M z) =
        Linearization.RealChart.curvature (fun _ ↦ (0 : ℂ →L[ℝ] ℂ))
          (fun _ ↦ v) (fun _ ↦ w) (s,z)) ∧
      Square.totalForm ![T v,T w] = -comoment M F y + 0 := by
  refine ⟨0,fun z ↦ (Square.curvature _ _ _ _).symm,?_⟩
  rw [horizontal_area,map_zero]
  simp

end Hamiltonian
end NonlinearBKNMorphism.Examples.EllipticSections
