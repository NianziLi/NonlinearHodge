import NonlinearBKNMorphism.Geometry.Linearization.SmoothSplittings

/-!
# Frames from an adapted product chart

An adapted product chart has a holomorphic base chart and a smooth
inverse in product coordinates. The vertical Cauchy–Riemann condition is
imposed on the fiber coordinate of the chart. We recover both frames and
the holomorphicity of the changes of fiber coordinates by differentiation.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)
  (A : AlmostConnection P) (D : QuotientDbar P)


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

/-- A local product coordinate compatible with the given vertical complex
structure. No connection or section is used to define the chart. -/
structure ProductChart (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] where
  d : OpenPartialHomeomorph S B
  c : OpenPartialHomeomorph X (B × W)
  base : ContMDiffOn IC IC 2 d d.source
  invBase : ContMDiffOn IC IC 2 d.symm d.target
  real : ContMDiffOn IB IB ∞ d d.source
  invReal : ContMDiffOn IB IB ∞ d.symm d.target
  chart : ContMDiffOn IX 𝓘(ℝ,B × W) ∞ c c.source
  inv : ContMDiffOn 𝓘(ℝ,B × W) IX ∞ c.symm c.target
  over : ∀ x ∈ c.source, P.f x ∈ d.source ∧ (c x).1 = d (P.f x)
  cr : ∀ x ∈ c.source, VerticalCR P (fun y => (c y).2) x

namespace ProductChart

variable {P} (C : ProductChart P W) {x : X} {y : B × W} {s : S}

abbrev g (x : X) := (C.c x).2

theorem projection (hy : y ∈ C.c.target) : P.f (C.c.symm y) = C.d.symm y.1 := by
  obtain ⟨h₁,h₂⟩ := C.over _ (C.c.map_target hy)
  rw [C.c.right_inv hy] at h₂
  rw [h₂, C.d.left_inv h₁]

theorem decode (hx : x ∈ C.c.source) : C.c.symm (C.d (P.f x),C.g x) = x := by
  rw [← (C.over x hx).2]
  exact C.c.left_inv hx

theorem chartAt (hx : x ∈ C.c.source) : ContMDiffAt IX IW ∞ C.c x :=
  C.chart.contMDiffAt (C.c.open_source.mem_nhds hx)

theorem invAt (hy : y ∈ C.c.target) : ContMDiffAt IW IX ∞ C.c.symm y :=
  C.inv.contMDiffAt (C.c.open_target.mem_nhds hy)

theorem fiberAt (hx : x ∈ C.c.source) : ContMDiffAt IX 𝓘(ℝ,W) ∞ C.g x := by
  have h : ContMDiffAt IW 𝓘(ℝ,W) ∞ Prod.snd (C.c x) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact h.comp x (C.chartAt hx)

theorem baseAt (hs : s ∈ C.d.source) : ContMDiffAt IB IB ∞ C.d s :=
  C.real.contMDiffAt (C.d.open_source.mem_nhds hs)

theorem invBaseAt {t : B} (ht : t ∈ C.d.target) : ContMDiffAt IB IB ∞ C.d.symm t :=
  C.invReal.contMDiffAt (C.d.open_target.mem_nhds ht)

theorem base_hol (hs : s ∈ C.d.source) : ContMDiffAt IC IC 2 C.d s :=
  C.base.contMDiffAt (C.d.open_source.mem_nhds hs)

theorem inv_hol {t : B} (ht : t ∈ C.d.target) : ContMDiffAt IC IC 2 C.d.symm t :=
  C.invBase.contMDiffAt (C.d.open_target.mem_nhds ht)

theorem base_left (hs : s ∈ C.d.source) (a : B) :
    baseD C.d.symm (C.d s) (mfderiv IC IC C.d s a) = a := by
  have he : C.d.symm ∘ C.d =ᶠ[𝓝 s] id := by
    filter_upwards [C.d.open_source.mem_nhds hs] with t ht
    exact C.d.left_inv ht
  have eq := he.mfderiv_eq (I := IB) (I' := IB)
  have d := (C.baseAt hs).mdifferentiableAt (by simp)
  rw [mfderiv_comp s ((C.invBaseAt (C.d.map_source hs)).mdifferentiableAt (by simp)) d,
    mfderiv_id] at eq
  rw [base_deriv_real ((C.base_hol hs).mdifferentiableAt two_ne_zero) d]
  exact DFunLike.congr_fun eq a

theorem base_right {t : B} (ht : t ∈ C.d.target) (a : B) :
    (mfderiv IC IC C.d (C.d.symm t) (baseD C.d.symm t a) : B) = a := by
  have he : C.d ∘ C.d.symm =ᶠ[𝓝 t] id := by
    filter_upwards [C.d.open_target.mem_nhds ht] with s hs
    exact C.d.right_inv hs
  have eq := he.mfderiv_eq (I := IB) (I' := IB)
  have d := (C.baseAt (C.d.map_target ht)).mdifferentiableAt (by simp)
  rw [mfderiv_comp t d ((C.invBaseAt ht).mdifferentiableAt (by simp)), mfderiv_id] at eq
  rw [base_deriv_real ((C.base_hol (C.d.map_target ht)).mdifferentiableAt two_ne_zero) d]
  exact DFunLike.congr_fun eq a

def baseFrame (hs : s ∈ C.d.source) : B ≃ₗ[ℂ] B :=
  LinearEquiv.ofBijective (mfderiv IC IC C.d s).toLinearMap (by
    constructor
    · exact Function.LeftInverse.injective (C.base_left hs)
    · intro b
      refine ⟨baseD C.d.symm (C.d s) b, ?_⟩
      have h := C.base_right (C.d.map_source hs) b
      rw [C.d.left_inv hs] at h
      exact h)

theorem inv_complex {t : B} (ht : t ∈ C.d.target) (a : B) :
    baseD C.d.symm t (Complex.I • a) = Complex.I • baseD C.d.symm t a := by
  apply (C.baseFrame (C.d.map_target ht)).injective
  rw [map_smul (C.baseFrame (C.d.map_target ht))]
  exact (C.base_right ht _).trans (congrArg (Complex.I • ·) (C.base_right ht _).symm)


/-- Differential of the inverse coordinate in a pure fiber direction. -/
def back (y : B × W) (w : W) : RealT B V (C.c.symm y) :=
  mfderiv IW IX C.c.symm y (0,w)

theorem back_vertical (hy : y ∈ C.c.target) (w : W) :
    bundleD (B := B) (V := V) P.f (C.c.symm y) (C.back y w) = 0 := by
  have eq : P.f ∘ C.c.symm =ᶠ[𝓝 y] C.d.symm ∘ Prod.fst := by
    filter_upwards [C.c.open_target.mem_nhds hy] with q hq
    exact C.projection hq
  have he := eq.mfderiv_eq (I := IW) (I' := IB)
  have ht : y.1 ∈ C.d.target := by
    obtain ⟨hs,es⟩ := C.over _ (C.c.map_target hy)
    rw [C.c.right_inv hy] at es
    rw [es]
    exact C.d.map_source hs
  have df : MDifferentiableAt IW IB Prod.fst y :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  rw [mfderiv_comp y ((P.smooth _).mdifferentiableAt (by simp))
    ((C.invAt hy).mdifferentiableAt (by simp)), mfderiv_comp y
      ((C.invBaseAt ht).mdifferentiableAt (by simp)) df, mfderiv_eq_fderiv,
        hasFDerivAt_fst.fderiv] at he
  exact (DFunLike.congr_fun he (0,w)).trans (map_zero (mfderiv IB IB C.d.symm y.1))

theorem back_fiber (hy : y ∈ C.c.target) (w : W) :
    fiberComponentD B V C.g (C.c.symm y) (C.back y w) = w := by
  have eq : C.g ∘ C.c.symm =ᶠ[𝓝 y] Prod.snd := by
    filter_upwards [C.c.open_target.mem_nhds hy] with q hq
    exact congrArg Prod.snd (C.c.right_inv hq)
  have he := eq.mfderiv_eq (I := IW) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp y ((C.fiberAt (C.c.map_target hy)).mdifferentiableAt (by simp))
    ((C.invAt hy).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      hasFDerivAt_snd.fderiv] at he
  exact DFunLike.congr_fun he (0,w)

theorem fiber_injective (hx : x ∈ C.c.source) {a b : verticalSpace B V P.f x}
    (hab : fiberComponentD B V C.g x a.val = fiberComponentD B V C.g x b.val) :
    a = b := by
  have hd := (C.baseAt (C.over x hx).1).mdifferentiableAt (by simp)
  have df := (P.smooth x).mdifferentiableAt (by simp)
  have hg := (C.fiberAt hx).mdifferentiableAt (by simp)
  let l : X → B × W := fun y => (C.d (P.f y),C.g y)
  have dl := (hd.comp x df).prodMk_space hg
  have el : mfderiv IX IW l x =
      (mfderiv IX IB (C.d ∘ P.f) x).prod (mfderiv IX 𝓘(ℝ,W) C.g x) := by
    apply HasMFDerivAt.mfderiv
    exact ⟨dl.continuousAt, (hd.comp x df).hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have e : C.c.symm ∘ l =ᶠ[𝓝 x] id := by
    filter_upwards [C.c.open_source.mem_nhds hx] with z hz
    exact C.decode hz
  have h : l x = C.c x := Prod.ext (C.over x hx).2.symm rfl
  have dk : MDifferentiableAt IW IX C.c.symm (l x) := by
    rw [h]
    exact (C.invAt (C.c.map_source hx)).mdifferentiableAt (by simp)
  have de := e.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp x dk dl, mfderiv_id] at de
  have et : mfderiv IX IW l x a.val = mfderiv IX IW l x b.val := by
    rw [el, mfderiv_comp x hd df]
    refine Prod.ext ?_ hab
    exact congrArg (mfderiv IB IB C.d (P.f x)) (a.property.trans b.property.symm)
  apply Subtype.ext
  exact (DFunLike.congr_fun de a.val).symm.trans
    ((congrArg (mfderiv IW IX C.c.symm (l x)) et).trans (DFunLike.congr_fun de b.val))

/-- The real graph of the relative complex structure is read by its
first component, with both halves of the chosen normalization included. -/
theorem coordinate_graph (hx : x ∈ C.c.source) (a : verticalSpace B V P.f x) :
    readCoord (fiberComponentD B V C.g x) (vec a.val ((-P.J x) a).val) =
      fiberComponentD B V C.g x a.val := by
  let L := fiberComponentD B V C.g x
  change (2 : ℂ)⁻¹ • (L a.val + Complex.I • L (-(P.J x a).val)) = L a.val
  have hv : L (P.J x a).val = Complex.I • L a.val := C.cr x hx a
  rw [map_neg, hv, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  exact half_complex _

variable [IsScalarTower ℝ ℂ W]

/-- The chart itself gives the actual complex frame of T10. -/
def frame (hx : x ∈ C.c.source) : P.T10 x ≃ₗ[ℂ] W := by
  let L := fiberComponentD B V C.g x
  refine LinearEquiv.ofBijective ((reader L).comp (P.T10 x).subtype) ⟨?_,?_⟩
  · intro a b hab
    obtain ⟨v,hv⟩ := (verticalGraphs P x a.val).1.mp a.property
    obtain ⟨w,hw⟩ := (verticalGraphs P x b.val).1.mp b.property
    change readCoord (fiberComponentD B V C.g x) a.val =
      readCoord (fiberComponentD B V C.g x) b.val at hab
    rw [hv,hw,C.coordinate_graph hx, C.coordinate_graph hx] at hab
    apply Subtype.ext
    rw [hv,hw,C.fiber_injective hx hab]
  · intro w
    have surj (y : B × W) (hy : y ∈ C.c.target) :
        ∃ a : verticalSpace B V P.f (C.c.symm y),
          fiberComponentD B V C.g (C.c.symm y) a.val = w :=
      ⟨⟨C.back y w,C.back_vertical hy w⟩,C.back_fiber hy w⟩
    have e := surj _ (C.c.map_source hx)
    rw [C.c.left_inv hx] at e
    obtain ⟨v,hv⟩ := e
    refine ⟨⟨vec v.val ((-P.J x) v).val,
      (verticalGraphs P x _).1.mpr ⟨v,rfl⟩⟩,?_⟩
    exact (C.coordinate_graph hx v).trans hv

theorem frame_read (hx : x ∈ C.c.source) (a : P.T10 x) :
    C.frame hx a = readCoord (fiberComponentD B V C.g x) a.val := rfl

omit [IsScalarTower ℝ ℂ W] in
theorem back_complex (hy : y ∈ C.c.target) (w : W) :
    C.back y (Complex.I • w) =
      (P.J (C.c.symm y) ⟨C.back y w, C.back_vertical hy w⟩).val := by
  let v : verticalSpace B V P.f (C.c.symm y) := ⟨C.back y w,C.back_vertical hy w⟩
  let a : verticalSpace B V P.f (C.c.symm y) :=
    ⟨C.back y (Complex.I • w),C.back_vertical hy _⟩
  apply congrArg Subtype.val (show a = P.J (C.c.symm y) v from ?_)
  apply C.fiber_injective (C.c.map_target hy)
  exact (C.back_fiber hy _).trans (((C.cr _ (C.c.map_target hy) v).trans
    (congrArg (Complex.I • ·) (C.back_fiber hy w))).symm)

abbrev transition (C' : ProductChart P W) (y : B × W) := C'.g (C.c.symm y)

theorem rel_transition (C' : ProductChart P W)
    (hy : y ∈ C.c.target) (hy' : C.c.symm y ∈ C'.c.source) :
    RelativeAt (C.transition C') y := by
  have dg := (C'.fiberAt hy').mdifferentiableAt (by simp)
  have dk := (C.invAt hy).mdifferentiableAt (by simp)
  have hr : DifferentiableAt ℝ (C.transition C') y :=
    mdifferentiableAt_iff_differentiableAt.mp (dg.comp y dk)
  refine ⟨hr,?_⟩
  have dj := (hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have e := mfderiv_comp y dg dk
  rw [mfderiv_eq_fderiv] at e
  have dv (w : W) : fderiv ℝ (fun z => C.transition C' (y.1,z)) y.2 w =
      fiberComponentD B V C'.g (C.c.symm y) (C.back y w) := by
    have h : fderiv ℝ (fun z => C.transition C' (y.1,z)) y.2 w =
        fderiv ℝ (C.transition C') y (0,w) := DFunLike.congr_fun (compAtImage hr dj rfl).fderiv w
    rw [h]
    exact DFunLike.congr_fun e (0,w)
  apply NonlinearHodge.PaperGeometry.LocalDolbeault.differentiableAt_of_dbar_eq_zero
    (compAtImage hr dj rfl).differentiableAt
  ext w
  change (2 : ℂ)⁻¹ • (fderiv ℝ (fun z => C.transition C' (y.1,z)) y.2 w +
    Complex.I • fderiv ℝ (fun z => C.transition C' (y.1,z)) y.2 (Complex.I • w)) = 0
  rw [dv, dv, C.back_complex hy]
  have hc : VerticalCR P C'.g (C.c.symm y) := C'.cr _ hy'
  rw [hc, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

abbrev baseTransition (C' : ProductChart P W) (t : B) := C'.d (C.d.symm t)

/-- The nonlinear transition conditions used in the descent follow from
the two product charts and their inverse identities. -/
theorem fiber_change (C' : ProductChart P W) (hy : y ∈ C.c.target)
    (hy' : C.c.symm y ∈ C'.c.source) :
    FiberChange P C.d C.d.symm C.g C'.g (C.transition C') y.1 y.2 (C.c.symm y) ∧
      C'.c.symm (C.baseTransition C' y.1,C.transition C' y) = C.c.symm y := by
  obtain ⟨hs,es⟩ := C.over _ (C.c.map_target hy)
  rw [C.c.right_inv hy] at es
  have ht : y.1 ∈ C.d.target := es.symm ▸ C.d.map_source hs
  have inv : C.d ∘ C.d.symm =ᶠ[𝓝 y.1] id := by
    filter_upwards [C.d.open_target.mem_nhds ht] with b hb
    exact C.d.right_inv hb
  refine ⟨⟨C.projection hy,congrArg Prod.snd (C.c.right_inv hy),inv,
    (C.baseAt (C.d.map_target ht)).mdifferentiableAt (by simp),
    (C.invBaseAt ht).mdifferentiableAt (by simp), C.inv_complex ht,
    (C.fiberAt (C.c.map_target hy)).mdifferentiableAt (by simp), ?_,
    C.rel_transition C' hy hy'⟩, ?_⟩
  · filter_upwards [C.c.open_source.mem_nhds (C.c.map_target hy)] with x hx
    exact (congrArg C'.g (C.decode hx)).symm
  · unfold baseTransition transition
    rw [← C.projection hy]
    exact C'.decode hy'

end ProductChart

end NonlinearBKNMorphism.Linearization.Curved
