import NonlinearBKNMorphism.Geometry.Linearization.SmoothSecond
import NonlinearBKNMorphism.Geometry.ComplexBundles.ProductHorizontalLift

/-!
# Smooth germs of the two quotient splittings

For the Dolbeault splitting we apply the actual product lift to the input
and then use the smooth projection and the quotient matrix of the splitting.
For the other splitting its defining local lifts give the required germ.
Both calculations allow a moving input vector.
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


variable {P} {x : X}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

/-- Coordinates of a moving antiholomorphic input in any pulled-back frame. -/
theorem anti_coordinates {a : X → antiSpace B} (A : Patch P) (ha : x ∈ A.dom)
    (hs : SmoothBaseAt B V P.f (fun y => (a y).val) x) :
    SmoothValueAt IX (fun y => decode (A.uMap y) (a y)) x := by
  obtain ⟨U,e,hu,he⟩ := P.locallyTrivial (P.f x)
  have hx : x ∈ e.source := by rw [he.source_eq]; exact hu
  let L := fun y => Trivialization.h (B := B) (V := V) e y (a y).val
  let Q := fun y => (barred (P.T10 y)).mkQ (L y)
  have hQ : SmoothQuotientAt P Q x :=
    ⟨L, Trivialization.smoothLift P he hx _ hs, Eventually.of_forall (fun _ => rfl)⟩
  have h₁ := (A.quotientSmooth_iff ha Q).mp hQ
  have h₂ := joint_apply (A.projection_smooth A ha ha) h₁
  apply (smoothPair_iff.mp h₂).2.congr_of_eventuallyEq
  filter_upwards [A.openDom.mem_nhds ha, e.open_source.mem_nhds hx] with y hy ey
  let v := decode (A.uMap y) (a y)
  change v = (decode (A.sMap y) (baseProjection P y
    (A.eMap y (decode (A.eMap y) (Q y))))).2
  have hv : A.sMap y (0,v) = baseProjection P y (Q y) := by
    rw [A.base_right hy]
    have hd : A.uMap y v = a y := apply_decode (A.uBij hy) _
    rw [hd]
    exact (Trivialization.liftRightInverse P he ey (a y).val).symm
  rw [apply_decode (A.eBij hy), ← hv, decode_apply (A.sBij hy)]

/-- A smooth antiholomorphic input has a smooth representative after
applying the Dolbeault operator. -/
theorem dbar_germ {a : X → antiSpace B}
    (hs : SmoothBaseAt B V P.f (fun y => (a y).val) x) :
    ∃ L : (y : X) → ComplexTangent B V y, SmoothComplexAt B V L x ∧
      ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y) = dbarLift P D y (a y) := by
  obtain ⟨A,ha⟩ := patches_cover P x
  have h₁ := joint_apply (D.property.1 A A x ha ha) (anti_coordinates A ha hs)
  have h₂ : SmoothQuotientAt P (fun y => D.val y (a y)) x := by
    apply (A.quotientSmooth_iff ha _).mpr
    apply h₁.congr_of_eventuallyEq
    filter_upwards [A.openDom.mem_nhds ha] with y hy
    change decode (A.eMap y) (D.val y (a y)) =
      decode (A.eMap y) (D.val y (A.uMap y (decode (A.uMap y) (a y))))
    rw [apply_decode (A.uBij hy)]
  obtain ⟨L, hL, hQ⟩ := h₂
  exact ⟨L,hL,hQ.mono fun y h => congrArg (identifyQuotient P y) h⟩


open ChartedSpace

/-- Smooth representative of the almost connection at a moving input. -/
theorem almost_germ {a : X → B}
    (hs : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y) (a y)) x) :
    ∃ L : (y : X) → ComplexTangent B V y, SmoothComplexAt B V L x ∧
      ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y) = A.sectionMap y (a y) := by
  classical
  let m := fun y => inputCoordinates P x y (a y)
  have dc : ContMDiffAt IX IX ∞ (chartAt (B × V) x) x := contMDiffAt_extChartAt
  have dm : ContMDiffAt IX 𝓘(ℝ,(B × V) × B) ∞ m x := dc.prodMk_space hs
  obtain ⟨U,L,ho,hu,dL,rep⟩ := A.smooth x (a x)
  have hm : ContMDiffAt 𝓘(ℝ,(B × V) × B) 𝓘(ℝ,(B × V) × (B × V)) ∞ L (m x) :=
    contMDiffAt_iff_contDiffAt.mpr (dL.contDiffAt (ho.mem_nhds hu))
  let R := fun (y : X) (z : ComplexTangent B V y) =>
    (P.T01 y).mkQ z = A.sectionMap y (a y) ∧
      (chartD B V x y (vr z), chartD B V x y (vi z)) = L (m y)
  have e : ∀ᶠ y in 𝓝 x, ∃ z, R y z := by
    filter_upwards [(chartAt (B × V) x).open_source.mem_nhds (mem_chart_source _ _),
      (P.smooth x).continuousAt.eventually
        ((chartAt B (P.f x)).open_source.mem_nhds (mem_chart_source _ _)),
      dm.continuousAt.eventually (ho.mem_nhds hu)] with y hy hf hw
    obtain ⟨r,t,h₁,h₂⟩ := rep y hy hf (a y) hw
    exact ⟨vec r t,h₁.symm,h₂.symm⟩
  let Z := fun y => if h : ∃ z, R y z then Classical.choose h else 0
  have hz : ∀ᶠ y in 𝓝 x, R y (Z y) := by
    filter_upwards [e] with y hy
    rw [show Z y = Classical.choose hy from dite_eq_left hy]
    exact Classical.choose_spec hy
  refine ⟨Z, ?_, hz.mono fun _ hy => hy.1⟩
  have hc : SmoothValueAt IX (fun y => (chartD B V x y (vr (Z y)),chartD B V x y (vi (Z y)))) x :=
    (hm.comp x dm).congr_of_eventuallyEq (hz.mono fun _ hy => hy.2)
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  exact smoothPair_iff.mp hc

/- Apply the coordinate differential to a smooth tangent germ by
differentiating its expression in a single fixed manifold chart. -/
omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedSpace ℂ W] [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] in
theorem tangent_eval {g : X → W} {a : (y : X) → RealT B V y}
    (hg : ContMDiffAt IX 𝓘(ℝ,W) ∞ g x) (ha : SmoothTangentAt B V a x) :
    ContMDiffAt IX 𝓘(ℝ,W) ∞ (fun y => fiberComponentD B V g y (a y)) x := by
  let c := chartAt (B × V) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt IX IX ∞ c x := contMDiffAt_extChartAt
  have hi : ContMDiffAt IX IX ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  let f := g ∘ c.symm
  have df : ContDiffAt ℝ ∞ f (c x) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp_of_eq hi (c.left_inv hx))
  have dd : ContMDiffAt IX 𝓘(ℝ,(B × V) →L[ℝ] W) ∞ (fderiv ℝ f) (c x) :=
    contMDiffAt_iff_contDiffAt.mpr (df.fderiv_right (m := ∞) (by simp))
  have eg : g =ᶠ[𝓝 x] f ∘ c := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact (congrArg g (c.left_inv hy)).symm
  apply ((dd.comp x hc).clm_apply ha).congr_of_eventuallyEq
  have de := (df.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [c.open_source.mem_nhds hx, eg.eventuallyEq_nhds, hc.continuousAt.eventually de]
    with y hy eq dy
  have dc : ContMDiffAt IX IX ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have dg := eq.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp y (dy.differentiableAt one_ne_zero).mdifferentiableAt
    (dc.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at dg
  exact DFunLike.congr_fun dg (a y)

/-- Both splittings applied to the same moving real vector have smooth
tangent representatives in the quotient convention of Section 2. -/
theorem splitting_germ {a : X → B}
    (hs : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y) (a y)) x)
    (p : Bool) :
    ∃ L : (y : X) → ComplexTangent B V y, SmoothComplexAt B V L x ∧
      ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y) = liftClass P A D p y (a y) := by
  cases p
  · apply dbar_germ D (a := fun y => baseBar (a y))
    refine ⟨P.f x,mem_chart_source _ _,hs,?_⟩
    have e : (fun y => inChartD ℂ (chartAt B (P.f x)) (P.f y) (vi (baseBar (a y)).val)) =
        fun y => Complex.I • chartVector ℂ B (P.f x) (P.f y) (a y) := by
      funext y
      change inChartD ℂ (chartAt B (P.f x)) (P.f y) (Complex.I • a y) = _
      rw [map_smul]
      rfl
    rw [e]
    let I : B →L[ℝ] B := (Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
    have di : ContMDiffAt IB IB ∞ I (chartVector ℂ B (P.f x) (P.f x) (a x)) :=
      contMDiffAt_iff_contDiffAt.mpr I.contDiff.contDiffAt
    exact di.comp x hs
  · exact almost_germ A hs

variable [IsScalarTower ℝ ℂ W]

/-- Read the quotient class in a fiberwise holomorphic coordinate.
The representative chosen by the local computation may differ from the
smooth one by an arbitrary section of the vertical (0,1) space. -/
theorem smooth_read {a : X → B} {g : X → W}
    (hs : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y) (a y)) x)
    (hg : ContMDiffAt IX 𝓘(ℝ,W) ∞ g x)
    (hv : ∀ᶠ y in 𝓝 x, VerticalCR P g y) (p : Bool) :
    ContMDiffAt IX 𝓘(ℝ,W) ∞ (fun y => readCoord (fiberComponentD B V g y)
      (representative P A D p y (a y))) x := by
  obtain ⟨L,⟨hr,hi⟩,hq⟩ := splitting_germ A D hs p
  have d₁ := tangent_eval hg hr
  have d₂ := tangent_eval hg hi
  have scale {f : X → W} (d : ContMDiffAt IX 𝓘(ℝ,W) ∞ f x) (r : ℂ) :
      ContMDiffAt IX 𝓘(ℝ,W) ∞ (fun y => r • f y) x := by
    let R : W →L[ℝ] W := (r • ContinuousLinearMap.id ℂ W).restrictScalars ℝ
    have dR : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ R (f x) :=
      contMDiffAt_iff_contDiffAt.mpr R.contDiff.contDiffAt
    exact dR.comp x d
  apply (scale (d₁.add (scale d₂ Complex.I)) ((2 : ℂ)⁻¹)).congr_of_eventuallyEq
  filter_upwards [hq, hv] with y hy hy'
  exact read_same _ (P.J y) (P.square y) _ hy' _ (L y)
    ((quotient_eq_iff _ _ _).mp ((class_eq P A D _ _ _).trans hy.symm))

/- For a holomorphic base chart the real and complex manifold
differentials have the same values. -/
omit [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ,B) 1 S]
    [FiniteDimensional ℂ B] in
theorem base_deriv_real {d : S → B} {s : S}
    (hc : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) d s)
    (hr : MDifferentiableAt IB IB d s) (a : B) :
    (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) d s a : B) = mfderiv IB IB d s a := by
  have h₀ := hc.2
  change DifferentiableWithinAt ℂ (fun t => d ((chartAt B s).symm t))
    ((id : B → B) ⁻¹' ((id : B → B) ⁻¹' (Set.univ : Set B)) ∩ Set.range id)
    (chartAt B s s) at h₀
  simp only [Set.preimage_univ, Set.univ_inter, Set.range_id, differentiableWithinAt_univ] at h₀
  rw [mfderiv, ite_eq_left hc, mfderiv, ite_eq_left hr]
  change fderivWithin ℂ (fun t => d ((chartAt B s).symm t)) (Set.range id) (chartAt B s s) a =
    fderivWithin ℝ (fun t => d ((chartAt B s).symm t)) (Set.range id) (chartAt B s s) a
  rw [Set.range_id, fderivWithin_univ, fderivWithin_univ, (h₀.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

variable {e : B → S} {d : S → B}

/-- Derivative of a fixed base direction in a moving base chart. -/
theorem smooth_base_input [IsManifold IB ∞ S]
    (hd : ContMDiffAt IB IB ∞ d (P.f x))
    (he : ContMDiffAt IB IB ∞ e (d (P.f x)))
    (hi : e ∘ d =ᶠ[𝓝 (P.f x)] id)
    (hne : ∀ᶠ s in 𝓝 (P.f x), MDifferentiableAt IB IB e (d s))
    (b : B) :
    ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y)
      (baseD e (d (P.f y)) b)) x := by
  let c := chartAt B (P.f x)
  have hx : P.f x ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt IB IB ∞ c (P.f x) := contMDiffAt_extChartAt
  have df : ContDiffAt ℝ ∞ (c ∘ e) (d (P.f x)) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp_of_eq he hi.eq_of_nhds)
  have h₁ := (df.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := b))
  have h₂ : ContMDiffAt IB IB ∞ (fun t => fderiv ℝ (c ∘ e) t b) (d (P.f x)) :=
    contMDiffAt_iff_contDiffAt.mpr h₁
  apply (h₂.comp x (hd.comp x (P.smooth x))).congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.eventually (c.open_source.mem_nhds hx),
    (P.smooth x).continuousAt.eventually hi, (P.smooth x).continuousAt.eventually hne]
    with y hy hy' he'
  have h₃ : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 c (P.f y) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have h₄ : ContMDiffAt IB IB ∞ c (P.f y) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hr := h₄.mdifferentiableAt (by simp)
  have eq : e (d (P.f y)) = P.f y := hy'
  have h₅ : MDifferentiableAt IB IB c (e (d (P.f y))) := eq.symm ▸ hr
  have de := mfderiv_comp (d (P.f y)) h₅ he'
  rw [mfderiv_eq_fderiv, eq] at de
  exact (base_deriv_real (h₃.mdifferentiableAt one_ne_zero) hr _).trans
    (DFunLike.congr_fun de.symm b)

namespace Charts

variable {u A D} {ι : Type*} (F : Charts P u A D ι W) {i : ι} {s : S}

/-- Smoothness assumptions on the charts only. The fiber coordinate must
read vertical vectors holomorphically in a neighborhood of the section. -/
structure SmoothAtlas : Prop where
  isOpen : ∀ i, IsOpen (F.dom i)
  coord : ∀ i s, s ∈ F.dom i → ContMDiffAt IB IB ∞ (F.coord i) s
  base : ∀ i s, s ∈ F.dom i → ContMDiffAt IB IB ∞ (F.e i) (F.coord i s)
  fiber : ∀ i s, s ∈ F.dom i → ContMDiffAt IX 𝓘(ℝ,W) ∞ (F.g i) (u.map s)
  inverse : ∀ i s, s ∈ F.dom i →
    ContMDiffAt 𝓘(ℝ,B × W) IX ∞ (F.k i) (F.coord i s,F.U i (F.coord i s))
  cr : ∀ i s, s ∈ F.dom i → ∀ᶠ x in 𝓝 (u.map s), VerticalCR P (F.g i) x

omit [IsScalarTower ℝ ℂ W] in
theorem decode_graph (hi : s ∈ F.dom i) :
    F.k i (F.coord i s,F.U i (F.coord i s)) = u.map s :=
  (F.adapted i s hi).decode.trans (congrArg u.map (F.inverse i s hi))

omit [IsScalarTower ℝ ℂ W] in
theorem fiber_charts (h : F.SmoothAtlas) : F.FiberCharts := by
  intro i s hi
  have hc := h.cr i s hi
  rw [← F.decode_graph hi] at hc
  exact (h.inverse i s hi).continuousAt.eventually hc

omit [IsScalarTower ℝ ℂ W] in
theorem chart_projection (hi : s ∈ F.dom i) :
    ∀ᶠ y in 𝓝 (F.coord i s,F.U i (F.coord i s)), F.coord i (P.f (F.k i y)) = y.1 := by
  obtain ⟨τ,K,_,h⟩ := F.overlap i i s hi hi
  filter_upwards [h.change] with y hy
  rw [hy.1.point]
  exact hy.1.inv.eq_of_nhds

variable [IsManifold 𝓘(ℝ,B) ∞ S]

omit [IsScalarTower ℝ ℂ W] in
theorem smooth_chart_input (h : F.SmoothAtlas) (hi : s ∈ F.dom i) (b : B) :
    ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f (u.map s)) (P.f y)
      (baseD (F.e i) (F.coord i (P.f y)) b)) (u.map s) := by
  apply smooth_base_input (e := F.e i) (d := F.coord i) _ _ _ _ b
  · rw [u.right]
    exact h.coord i s hi
  · rw [u.right]
    exact h.base i s hi
  · rw [u.right]
    filter_upwards [(h.isOpen i).mem_nhds hi] with y hy
    exact F.inverse i y hy
  · rw [u.right]
    filter_upwards [(h.isOpen i).mem_nhds hi] with y hy
    exact (F.adapted i y hy).base

/-- Smoothness of the two contracted lifts is a consequence of the
original quotient splittings, with no hypothesis on lift coefficients. -/
theorem smooth_lift (h : F.SmoothAtlas) (hi : s ∈ F.dom i) (p : Bool) (b : B) :
    ContDiffAt ℝ ∞ (F.lift i p b) (F.coord i s,F.U i (F.coord i s)) := by
  let a := fun y => baseD (F.e i) (F.coord i (P.f y)) b
  have d := smooth_read A D (a := a) (F.smooth_chart_input h hi b)
    (h.fiber i s hi) (h.cr i s hi) p
  have e := d.comp_of_eq (h.inverse i s hi) (F.decode_graph hi)
  apply (contMDiffAt_iff_contDiffAt.mp e).congr_of_eventuallyEq
  filter_upwards [F.chart_projection hi] with y hy
  unfold lift coefficient
  rw [Function.comp_apply]
  unfold a
  rw [hy]

theorem smoothData_of_atlas (h : F.SmoothAtlas) : F.SmoothData :=
  ⟨fun i s hi => F.section_smooth hi (h.base i s hi) (h.fiber i s hi),
    fun _ _ hi => F.smooth_lift h hi⟩

/-- Proposition 2.22 on any smooth adapted atlas with compatible fiber
Christoffel symbols. All differentiability requirements for the frame
columns of the first derivatives have been discharged. -/
theorem smooth_second_of_atlas (h : F.SmoothAtlas) (p q : Bool) :
    ∃! L : TypedTensor P u p q × TypedTensor P u p q,
      F.SmoothTensor L.1 ∧ F.SmoothTensor L.2 ∧
      F.RepresentsSecond p q (fun s b c => L.1 s b c) ∧
      F.RepresentsCurvature p q (fun s b c => L.2 s b c) ∧ L.1 = -L.2 :=
  F.smooth_second_derivative (F.fiber_charts h) (F.smoothData_of_atlas h) p q

end Charts

end NonlinearBKNMorphism.Linearization.Curved
