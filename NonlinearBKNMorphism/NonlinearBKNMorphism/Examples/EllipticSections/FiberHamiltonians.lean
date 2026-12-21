import NonlinearBKNMorphism.Examples.EllipticSections.MeanZero
import NonlinearBKNMorphism.Examples.EllipticSections.TranslationMetricForms
import NonlinearBKNMorphism.Examples.EllipticSections.SuspensionFrames

/-!
# All Hamiltonian fields on the fibers of Example 4.20

A vertical field belongs to the domain exactly when it is Hamiltonian in
one (equivalently, every) horizontal identification with the model torus.
The choice of lift in the definition of the comoment has no effect.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.FullMeanZero

open Subexamples.Conic.Elliptic TranslationFrame Filter Set Topology VectorField MeasureTheory
open Graphs Graphs.Suspension Coupling Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Examples.EllipticSections.Hamiltonian
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "E" => ℂ × ℂ
local notation "J" => 𝓘(ℂ,ℂ)
local notation "K" => 𝓘(ℂ,ℂ × ℂ)
local notation "R" => 𝓘(ℝ,ℂ)
local notation "T" => 𝓘(ℝ,ℂ × ℂ)

variable (L M : PeriodPair) (a : Base M)

local instance realBase (L : PeriodPair) : IsManifold R ∞ (Base L) :=
  Subfibrations.realAtlasOfComplex _ _

local instance realElliptic : IsManifold T ∞ (Space L M a) :=
  Subfibrations.realAtlasOfComplex _ _

local notation "X" => Space L M a
local notation "f" => project L M a
local notation "Q" => quotient L M a

abbrev Field := (x : X) → TangentSpace T x

def domain (s : Base L) : Submodule ℝ ({x : X // f x = s} → E) where
  carrier := {A | ∀ t : ℂ, ∀ ht : projection L t = s, ∃ U : fields M, ∀ y,
    A ⟨fiber L M a t y,(project_fiber L M a t y).trans ht⟩ = (0,U.val y)}
  zero_mem' := fun _ _ => ⟨0, fun _ => rfl⟩
  add_mem' := by
    intro A B hA hB t ht
    obtain ⟨U,hu⟩ := hA t ht
    obtain ⟨V,hv⟩ := hB t ht
    refine ⟨U + V,fun y => ?_⟩
    rw [Pi.add_apply,hu,hv,Prod.mk_add_mk,add_zero]
    rfl
  smul_mem' := by
    intro c A hA t ht
    obtain ⟨U,hu⟩ := hA t ht
    refine ⟨c • U,fun y => ?_⟩
    rw [Pi.smul_apply,hu,Prod.smul_mk,smul_zero]
    rfl

def read (s : Base L) (t : ℂ) (ht : projection L t = s) :
    domain L M a s →ₗ[ℝ] fields M where
  toFun A := ⟨fun y => (A.val ⟨fiber L M a t y,(project_fiber L M a t y).trans ht⟩).2,by
    obtain ⟨U,hu⟩ := A.property t ht
    convert U.property using 1
    funext y
    rw [hu]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def point (x : X) := ((spaceCover L M a).surjective x).choose

theorem point_fiber (x : X) :
    fiber L M a (point L M a x).1 (projection M (point L M a x).2) = x := by
  rw [fiber_quotient]
  exact ((spaceCover L M a).surjective x).choose_spec

theorem point_proj (x : X) : projection L (point L M a x).1 = f x := by
  rw [← project_fiber L M a _ (projection M (point L M a x).2),point_fiber]

def full : FiberComoment ℂ ℂ f where
  space := domain L M a
  vertical := by
    intro s A hA x
    have ht := (point_proj L M a x.val).trans x.property
    obtain ⟨U,hu⟩ := hA _ ht
    have he := hu (projection M (point L M a x.val).2)
    have hx : (⟨fiber L M a (point L M a x.val).1 (projection M (point L M a x.val).2),
        (project_fiber L M a _ _).trans ht⟩ : {z : X // f z = s}) = x :=
      Subtype.ext (point_fiber L M a _)
    rw [hx] at he
    exact ((ellipticFrame L M a).projectionD x.val (A x)).trans (congrArg Prod.fst he)
  μ x := (LinearMap.proj (projection M (point L M a x).2)).comp
    ((comoment M).comp (read L M a _ _ (point_proj L M a x)))

variable {L M a} {t : ℂ} {Z : Field L M a}

theorem member {U : fields M} (h : ∀ y, Z (fiber L M a t y) = (0,U.val y)) :
    FiberComoment.along f Z (projection L t) ∈ (full L M a).space (projection L t) := by
  intro s hs
  obtain ⟨y,hy⟩ := (fiber_bijective L M a t).2
    ⟨fiber L M a s 0,(project_fiber L M a _ _).trans hs⟩
  obtain ⟨n,hn,_⟩ := (orbit_iff L M a s t 0 y).mp (congrArg Subtype.val hy.symm)
  refine ⟨Hamiltonian.transport (Translations.period a n) U, fun z => ?_⟩
  change Z (fiber L M a s z) = _
  rw [hn,monodromy,h]
  rfl

theorem eval_fiber {U : fields M} (h : ∀ y, Z (fiber L M a t y) = (0,U.val y))
    (y : Base M) : (full L M a).value Z (fiber L M a t y) = comoment M U y := by
  let x := fiber L M a t y
  let p := point L M a x
  have hZ : FiberComoment.along f Z (f x) ∈ (full L M a).space (f x) := by
    rw [show f x = projection L t from project_fiber L M a _ _]
    exact member h
  rw [FiberComoment.value_eq _ _ hZ]
  obtain ⟨n,hn,hy⟩ := (orbit_iff L M a p.1 t (projection M p.2) y).mp (point_fiber L M a x)
  have hr : read L M a (f x) p.1 (point_proj L M a x) ⟨_,hZ⟩ =
      Hamiltonian.transport (Translations.period a n) U := by
    apply Subtype.ext
    funext z
    change (Z (fiber L M a p.1 z)).2 = _
    rw [hn,monodromy,h]
    rfl
  change comoment M (read L M a _ _ (point_proj L M a x) ⟨_,hZ⟩) (projection M p.2) = _
  rw [hr,Hamiltonian.parallel,← hy]

variable (L M a)

theorem quotient_smooth : ContMDiff T T ∞ Q := by
  intro p
  refine smooth_at (Eventually.of_forall fun z => ?_)
  let u := ((spaceCover L M a).surjective (Q z)).choose
  obtain ⟨c,hc⟩ := translated L M a u z (mem_chart_source _ _)
  exact (show HasMFDerivAt K K Q z (ContinuousLinearMap.id ℂ E) from
    ⟨(QuotientAddGroup.isQuotientMap_mk (lattice L M a)).continuous.continuousAt,
      (((hasFDerivAt_id z).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩).mdifferentiableAt

theorem quotient_D (p : E) :
    mfderiv T T Q p = ContinuousLinearMap.id ℝ E := by
  let u := ((spaceCover L M a).surjective (Q p)).choose
  obtain ⟨c,hc⟩ := translated L M a u p (mem_chart_source _ _)
  exact (show HasMFDerivAt T T Q p (ContinuousLinearMap.id ℝ E) from
    ⟨(quotient_smooth L M a p).continuousAt,
      (((hasFDerivAt_id p).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩).mfderiv

def lift (Z : Field L M a) (p : E) : E := Z (Q p)

theorem pullback (Z : Field L M a) :
    mpullback T T Q Z = lift L M a Z := by
  funext p
  rw [mpullback_apply,quotient_D]
  exact congrArg (fun A : E →L[ℝ] E => A (Z (Q p))) ContinuousLinearMap.inverse_id

variable {L M a} {W : Field L M a} {p : E}

abbrev Regular (Z : Field L M a) (x : X) :=
  ContMDiffAt T (ModelWithCorners.tangent T) ∞ (fun y => (⟨y,Z y⟩ : TangentBundle T X)) x

theorem lift_smooth (h : Regular Z (Q p)) : ContDiffAt ℝ ∞ (lift L M a Z) p := by
  have he : (mfderiv T T Q p).IsInvertible := by
    rw [quotient_D]
    exact ⟨ContinuousLinearEquiv.refl _ _,rfl⟩
  have hh := ContMDiffAt.mpullback_vectorField_preimage (V := Z) h (quotient_smooth L M a p)
    he (by simp)
  rw [pullback] at hh
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiff_snd_tangentBundle_modelSpace E T).contMDiffAt.comp p hh)

theorem lift_bracket (h : Regular Z (Q p)) (k : Regular W (Q p)) :
    mlieBracket T Z W (Q p) = lieBracket ℝ (lift L M a Z) (lift L M a W) p := by
  let _ : IsManifold T (minSmoothness ℝ 2) X :=
    (realElliptic L M a).of_le (by simp)
  have he := mpullback_mlieBracket (V := Z) (W := W)
    (ContMDiffAt.mdifferentiableAt h (by simp)) (ContMDiffAt.mdifferentiableAt k (by simp))
    (quotient_smooth L M a p) (by simp)
  rw [pullback,pullback,pullback] at he
  refine he.trans ?_
  exact congrFun ((mlieBracketWithin_eq_lieBracketWithin
    (V := fun p => lift L M a Z p) (W := fun p => lift L M a W p) (s := univ)).trans
    lieBracketWithin_univ) p

/-- An extension in the lifted base parameter only. This preserves the
entire fiber and agrees with the identity near the chosen parameter. -/
theorem local_parameter {s : Set ℂ} (hs : s ∈ 𝓝 t) :
    ∃ σ : ℂ → ℂ, ContDiff ℝ ∞ σ ∧ (∀ z, σ z ∈ s) ∧ σ =ᶠ[𝓝 t] id := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump t := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun z => t + b z • (z - t),
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const)),fun z => hr' ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg b.nonneg,← dist_eq_norm]
    by_cases hz : dist z t < r
    · exact (mul_le_of_le_one_left dist_nonneg b.le_one).trans_lt hz
    · rw [b.zero_of_le_dist (le_of_not_gt hz),zero_mul]
      exact hr
  · filter_upwards [Metric.closedBall_mem_nhds t b.rIn_pos] with z hz
    rw [b.one_of_mem_closedBall hz,one_smul,add_sub_cancel,id_eq]

variable {r : Base L}

theorem family (h : (full L M a).Admissible Z r)
    (ht : projection L t ∈ (chartAt ℂ r).source) :
    ∃ U : ℂ → fields M, SmoothFamily U ∧
      ∀ᶠ s in 𝓝 t, ∀ y, Z (fiber L M a s y) = (0,(U s).val y) := by
  have hn : projection L ⁻¹' (chartAt ℂ r).source ∈ 𝓝 t :=
    (covering L).continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ r).open_source.mem_nhds ht)
  obtain ⟨σ,hσ,hσ',he⟩ := local_parameter hn
  have hd (s : ℂ) : FiberComoment.along f Z (projection L (σ s)) ∈
      (full L M a).space (projection L (σ s)) := by
    have hx := h (fiber L M a (σ s) 0) (by rw [project_fiber]; exact hσ' s)
    rw [project_fiber] at hx
    exact hx.2
  let U (s : ℂ) := (hd s (σ s) rfl).choose
  have hu (s : ℂ) (y : Base M) : Z (fiber L M a (σ s) y) = (0,(U s).val y) :=
    (hd s (σ s) rfl).choose_spec y
  refine ⟨U,?_,?_⟩
  · let ψ : E → E := fun p => (σ p.1,p.2)
    have hψ : ContDiff ℝ ∞ ψ := (hσ.comp contDiff_fst).prodMk contDiff_snd
    have hv : (fun p : E => (U p.1).val (projection M p.2)) =
        fun p => (lift L M a Z (ψ p)).2 := by
      funext p
      have e := hu p.1 (projection M p.2)
      rw [fiber_quotient] at e
      exact (congrArg Prod.snd e).symm
    rw [SmoothFamily,hv,contDiff_iff_contDiffAt]
    intro p
    have hx : f (Q (ψ p)) ∈ (chartAt ℂ r).source := by
      change f (Q (σ p.1,p.2)) ∈ _
      rw [← fiber_quotient,project_fiber]
      exact hσ' _
    exact ((lift_smooth (h _ hx).1).comp p hψ.contDiffAt).snd
  · filter_upwards [he] with s hs
    intro y
    exact (congrArg (fun u => Z (fiber L M a u y)) hs.symm).trans (hu s y)

variable {U : ℂ → fields M}

def Matches (Z : Field L M a) (U : ℂ → fields M) (t : ℂ) : Prop :=
  ∀ᶠ s in 𝓝 t, ∀ y, Z (fiber L M a s y) = (0,(U s).val y)

theorem Matches.lift_eq (h : Matches Z U t) (z : ℂ) :
    lift L M a Z =ᶠ[𝓝 (t,z)] verticalLift U := by
  filter_upwards [continuousAt_fst.eventually h] with p hp
  change Z (Q (p.1,p.2)) = _
  rw [← fiber_quotient,hp]
  rfl

theorem Matches.value_eq (h : Matches Z U t) (z : ℂ) :
    (full L M a).value Z ∘ Q =ᶠ[𝓝 (t,z)] lifted (fun s => comoment M (U s)) := by
  filter_upwards [continuousAt_fst.eventually h] with p hp
  change (full L M a).value Z (Q (p.1,p.2)) = _
  rw [← fiber_quotient,eval_fiber hp]
  rfl

theorem descend {F : X → ℝ} (h : ContDiffAt ℝ ∞ (F ∘ Q) p) :
    ContMDiffAt T 𝓘(ℝ,ℝ) ∞ F (Q p) := by
  let e := spaceChart L M a p
  have hx : Q p ∈ e.source :=
    ((spaceCover L M a).isLocalHomeomorph (quotient L M a) (lattice L M a)).apply_self_mem_localInverseAt_source
  have he : e (Q p) = p :=
    ((spaceCover L M a).isLocalHomeomorph (quotient L M a) (lattice L M a)).localInverseAt_apply_self
  have hm : e ∈ atlas E X := mem_range_self p
  have hd : ContMDiffAt T T ∞ e (Q p) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hm) hx
  have hq : ContMDiffAt T 𝓘(ℝ,ℝ) ∞ (F ∘ Q) (e (Q p)) := by
    rw [he]
    exact contMDiffAt_iff_contDiffAt.mpr h
  refine (hq.comp (Q p) hd).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg F (spaceChart_right L M a p hy).symm

theorem Matches.smooth (h : Matches Z U t) (hu : SmoothFamily U) (z : ℂ) :
    ContMDiffAt T 𝓘(ℝ,ℝ) ∞ ((full L M a).value Z) (Q (t,z)) :=
  descend ((show ContDiff ℝ ∞ (lifted (fun s => comoment M (U s))) from
    smooth_family hu).contDiffAt.congr_of_eventuallyEq (h.value_eq z))

theorem Matches.deriv (h : Matches Z U t) (hu : SmoothFamily U) (z : ℂ) (v : E) :
    mfderiv T 𝓘(ℝ,ℝ) ((full L M a).value Z) (Q (t,z)) v =
      fderiv ℝ (lifted (fun s => comoment M (U s))) (t,z) v := by
  have he := mfderiv_comp (t,z) ((h.smooth hu z).mdifferentiableAt (by simp))
    ((quotient_smooth L M a (t,z)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,(h.value_eq z).fderiv_eq,quotient_D] at he
  exact congrArg (fun A : E →L[ℝ] ℝ => A v) he.symm

theorem normalized (h : (full L M a).Admissible Z r)
    (ht : projection L t ∈ (chartAt ℂ r).source) :
    ∫ y, (full L M a).value Z (fiber L M a t y) ∂flatVolume M = 0 := by
  obtain ⟨U,_,hu⟩ := family h ht
  simp only [eval_fiber hu.self_of_nhds]
  exact moment_zero (U t)


end NonlinearBKNMorphism.Examples.EllipticSections.FullMeanZero
