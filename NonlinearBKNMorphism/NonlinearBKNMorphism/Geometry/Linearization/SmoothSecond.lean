import NonlinearBKNMorphism.Geometry.Linearization.TensorialSecond

/-!
# Smoothness of the tensor in Proposition 2.22

In an adapted chart the curvature uses only the first real differential
of the lift and its values. This gives smoothness of the curvature and
of the covariant exterior derivative, without differentiating the
Christoffel coefficients that cancel by symmetry. We check smoothness
in the normed space of continuous bilinear maps in every chart.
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
  [IsScalarTower ℝ ℂ W]

/-- Smooth dependence of a continuous linear operator can be checked
column by column when the source is finite dimensional. -/
private theorem smooth_of_columns {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : E → F →L[ℝ] G} {t : E}
    (h : ∀ b, ContDiffAt ℝ ∞ (fun y => L y b) t) : ContDiffAt ℝ ∞ L t := by
  classical
  let e := Module.finBasis ℝ F
  let A := fun i => ContinuousLinearMap.smulRightL ℝ F G
    (LinearMap.toContinuousLinearMap (e.coord i))
  have eq : L = fun y => ∑ i, A i (L y (e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro b
    simp only [sum_apply]
    change L y b = ∑ i, e.repr b i • L y (e i)
    simpa only [map_sum, map_smul] using (congrArg (L y) (e.sum_repr b)).symm
  rw [eq]
  exact ContDiffAt.sum fun i _ => (A i).contDiff.contDiffAt.comp t (h (e i))

variable {G H : B × W → W} {t : B} {z₀ : W} {U : B → W}

/-- One of the two brackets of horizontal lifts before antisymmetrizing. -/
def term (G H : B × W → W) (p : Bool) (b : B) (y : B × W) : W :=
  basePart H p b y.1 y.2 + fderiv ℝ H y (0,G y)

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem curvature_real (hG : RelativeAt G (t,z₀)) (hH : RelativeAt H (t,z₀))
    (p q : Bool) (b c : B) :
    chartCurvature p q G H (t,z₀) b c =
      term G H p b (t,z₀) - term H G q c (t,z₀) := by
  have eq {K : B × W → W} (hK : RelativeAt K (t,z₀)) (r : Bool) (a : B) :
      delta r (fun y => K (y,z₀)) t a = basePart K r a t z₀ := by
    have d := hK.real.hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const z₀ t))
    have de (v : B) : fderiv ℝ (fun y => K (y,z₀)) t v = fderiv ℝ K (t,z₀) (v,0) :=
      DFunLike.congr_fun d.fderiv v
    rw [delta, de, de]
    rfl
  dsimp only [chartCurvature, fieldBracket, term]
  rw [eq hH, eq hG, vertical_eq hH, vertical_eq hG]
  dsimp only [verticalD]
  abel

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem term_smooth (hG : ContDiffAt ℝ ∞ G (t,z₀)) (hH : ContDiffAt ℝ ∞ H (t,z₀))
    (p : Bool) (b : B) : ContDiffAt ℝ ∞ (term G H p b) (t,z₀) := by
  have d := hH.fderiv_right (m := ∞) (by simp)
  have e (a : B) := d.clm_apply (contDiffAt_const (c := (a,(0 : W))))
  have dv := d.clm_apply ((contDiffAt_const (c := (0 : B))).prodMk hG)
  refine ContDiffAt.add ?_ dv
  cases p
  · exact ((e b).add ((e (Complex.I • b)).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
  · exact ((e b).sub ((e (Complex.I • b)).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)

variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)
  (A : AlmostConnection P) (D : QuotientDbar P)


namespace Charts

variable {P u A D} {ι : Type*} (F : Charts P u A D ι W) {i : ι} {s : S}
    {p q : Bool}

/-- Smoothness of the section and the contracted nonlinear lifts in the
adapted charts. No regularity assumption on their derivatives is needed. -/
structure SmoothData : Prop where
  sectionIn : ∀ i s, s ∈ F.dom i → ContDiffAt ℝ ∞ (F.U i) (F.coord i s)
  lifts : ∀ i s, s ∈ F.dom i → ∀ p b,
    ContDiffAt ℝ ∞ (F.lift i p b) (F.coord i s,F.U i (F.coord i s))

theorem smooth_curvature (h : F.SmoothData) (hi : s ∈ F.dom i)
    (p q : Bool) (b c : B) :
    ContDiffAt ℝ ∞ (F.curvature i p q b c) (F.coord i s) := by
  have hG := h.lifts i s hi p b
  have hH := h.lifts i s hi q c
  have d := (term_smooth hG hH p b).sub (term_smooth hH hG q c)
  have g : ContDiffAt ℝ ∞ (fun y => (y,F.U i y)) (F.coord i s) :=
    contDiffAt_id.prodMk (h.sectionIn i s hi)
  apply (d.comp (F.coord i s) g).congr_of_eventuallyEq
  filter_upwards [F.near i s hi] with y hy
  have e := curvature_real (F.rel i _ hy.1 p b) (F.rel i _ hy.1 q c) p q b c
  rw [hy.2] at e
  exact e

theorem smooth_second (h : F.SmoothData) (hi : s ∈ F.dom i)
    (p q : Bool) (b c : B) :
    ContDiffAt ℝ ∞ (F.second i p q b c) (F.coord i s) := by
  apply (F.smooth_curvature h hi p q b c).neg.congr_of_eventuallyEq
  filter_upwards [F.near i s hi] with y hy
  have e := F.second_eq hy.1 p q b c
  rw [hy.2] at e
  exact e

omit [IsScalarTower ℝ ℂ W] in
private theorem twist_real (p : Bool) (r : ℝ) : twist p r = (r : ℂ) := by
  cases p <;> simp [twist]

/-- Real bilinear coordinates of a typed tensor at a point of a chart. -/
def atFrame (T : TypedTensor P u p q) (i : ι) (s : S) (hi : s ∈ F.dom i) :
    B →L[ℝ] B →L[ℝ] W := by
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let R := F.frame i s hi
  let E := (F.baseFrame i s hi).symm
  have cv (r : ℝ) (b : B) : r • b = (r : ℂ) • b :=
    (IsScalarTower.algebraMap_smul ℂ r b).symm
  have cw (r : ℝ) (w : W) : (r : ℂ) • w = r • w := IsScalarTower.algebraMap_smul ℂ r w
  exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun b => LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := fun c => R (T s (E b) (E c))
      map_add' := by intro c d; rw [map_add, map_add, map_add]
      map_smul' := by
        intro r c
        rw [cv, map_smul, map_smulₛₗ, twist_real, map_smul, cw]
        rfl }
    map_add' := by
      intro b d
      ext c : 1
      change R (T s (E (b+d)) (E c)) = R (T s (E b) (E c)) + R (T s (E d) (E c))
      rw [map_add, map_add, LinearMap.add_apply, map_add]
    map_smul' := by
      intro r b
      ext c : 1
      change R (T s (E (r • b)) (E c)) = r • R (T s (E b) (E c))
      rw [cv, map_smul, map_smulₛₗ, twist_real, LinearMap.smul_apply, map_smul, cw] }

/-- Coordinate function on the base chart. The zero extension off the
domain never enters a jet at a chart point by the neighborhood property. -/
def atlasValue (T : TypedTensor P u p q) (i : ι) (y : B) :
    B →L[ℝ] B →L[ℝ] W := by
  classical
  exact if h : F.e i y ∈ F.dom i then F.atFrame T i (F.e i y) h else 0

/-- The usual smoothness condition tested in each adapted trivialization,
with the topology of continuous bilinear operators. -/
def SmoothTensor (T : TypedTensor P u p q) : Prop :=
  ∀ i s, s ∈ F.dom i → ContDiffAt ℝ ∞ (F.atlasValue T i) (F.coord i s)

theorem smooth_of_representative (T : TypedTensor P u p q)
    (f : ι → B → B → B → W)
    (hr : ∀ i s (hi : s ∈ F.dom i) b c, F.frame i s hi (T s b c) =
      f i (F.baseFrame i s hi b) (F.baseFrame i s hi c) (F.coord i s))
    (hs : ∀ i s, s ∈ F.dom i → ∀ b c, ContDiffAt ℝ ∞ (f i b c) (F.coord i s)) :
    F.SmoothTensor T := by
  classical
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  intro i s hi
  apply smooth_of_columns
  intro b
  apply smooth_of_columns
  intro c
  apply (hs i s hi b c).congr_of_eventuallyEq
  filter_upwards [F.near i s hi] with y hy
  rw [atlasValue, dite_eq_left hy.1]
  let E := F.baseFrame i (F.e i y) hy.1
  have e := hr i _ hy.1 (E.symm b) (E.symm c)
  unfold E at e
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at e
  exact e.trans (congrArg (f i b c) hy.2)

theorem smooth_curvatureTensor (hv : F.FiberCharts) (h : F.SmoothData) (p q : Bool) :
    F.SmoothTensor (F.curvatureTensor hv p q) :=
  F.smooth_of_representative _ (fun i => F.curvature i p q)
    (F.curvatureTensor_read hv p q) (fun _ _ hi => F.smooth_curvature h hi p q)

theorem smooth_secondTensor (hv : F.FiberCharts) (h : F.SmoothData) (p q : Bool) :
    F.SmoothTensor (F.secondTensor hv p q) :=
  F.smooth_of_representative _ (fun i => F.second i p q)
    (F.secondTensor_read hv p q) (fun _ _ hi => F.smooth_second h hi p q)

omit [IsScalarTower ℝ ℂ W] in
/-- The required regularity of the graph follows from the given smooth
section and smooth coordinates. -/
theorem section_smooth (hi : s ∈ F.dom i)
    (he : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (F.e i) (F.coord i s))
    (hg : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ (F.g i) (u.map s)) :
    ContDiffAt ℝ ∞ (F.U i) (F.coord i s) := by
  have d := hg.comp s (u.smooth s)
  have d' : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,W) ∞ (F.g i ∘ u.map)
      (F.e i (F.coord i s)) := by rwa [F.inverse i s hi]
  exact contMDiffAt_iff_contDiffAt.mp (d'.comp _ he)

/-- Only the finitely many contracted lifts of a base frame need be
checked. The neighborhood Cauchy–Riemann condition allows their linear
combinations to be identified with the original quotient coefficients. -/
theorem smoothData_of_frame (hv : F.FiberCharts)
    {n : ℕ} (β : Module.Basis (Fin n) ℂ B)
    (he : ∀ i s, s ∈ F.dom i → ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (F.e i) (F.coord i s))
    (hg : ∀ i s, s ∈ F.dom i → ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ (F.g i) (u.map s))
    (hβ : ∀ i s, s ∈ F.dom i → ∀ p a, ContDiffAt ℝ ∞ (F.lift i p (β a))
      (F.coord i s,F.U i (F.coord i s))) :
    F.SmoothData := by
  refine ⟨fun i s hi => F.section_smooth hi (he i s hi) (hg i s hi), ?_⟩
  intro i s hi p b
  let y := (F.coord i s,F.U i (F.coord i s))
  have hb : b ∈ Submodule.span ℂ (Set.range β) := by rw [β.span_eq]; exact Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    exact hβ i s hi p j
  | zero =>
    apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
    filter_upwards [F.lift_linear hv hi p 0 0 0] with z hz
    simpa using hz.2
  | add a b _ _ ha hb =>
    apply (ha.add hb).congr_of_eventuallyEq
    exact (F.lift_linear hv hi p a b 0).mono fun _ hz => hz.1
  | smul r a _ ha =>
    apply (ha.const_smul (twist p r)).congr_of_eventuallyEq
    exact (F.lift_linear hv hi p 0 a r).mono fun _ hz => hz.2

/-- Proposition 2.22 with smooth tensor fields on the original vertical
spaces. Each projection to a frame recovers the stated chart formula, and
the identity is an equality of smooth fields with both slots typed. -/
theorem smooth_second_derivative (hv : F.FiberCharts) (h : F.SmoothData) (p q : Bool) :
    ∃! L : TypedTensor P u p q × TypedTensor P u p q,
      F.SmoothTensor L.1 ∧ F.SmoothTensor L.2 ∧
      F.RepresentsSecond p q (fun s b c => L.1 s b c) ∧
      F.RepresentsCurvature p q (fun s b c => L.2 s b c) ∧ L.1 = -L.2 := by
  refine ⟨(F.secondTensor hv p q,F.curvatureTensor hv p q),
    ⟨F.smooth_secondTensor hv h p q, F.smooth_curvatureTensor hv h p q,
      F.secondTensor_read hv p q, F.curvatureTensor_read hv p q, rfl⟩, ?_⟩
  rintro ⟨L,R⟩ ⟨_,_,hL,hR,_⟩
  apply Prod.ext
  · funext s
    obtain ⟨i,hi⟩ := F.cover s
    ext b c : 2
    apply (F.frame i s hi).injective
    exact (hL i s hi b c).trans (F.secondTensor_read hv p q i s hi b c).symm
  · funext s
    obtain ⟨i,hi⟩ := F.cover s
    ext b c : 2
    apply (F.frame i s hi).injective
    exact (hR i s hi b c).trans (F.curvatureTensor_read hv p q i s hi b c).symm

end Charts

end NonlinearBKNMorphism.Linearization.Curved
