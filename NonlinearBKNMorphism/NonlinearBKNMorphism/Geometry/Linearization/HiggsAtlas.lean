import NonlinearBKNMorphism.Geometry.Linearization.FrameChange
import NonlinearBKNMorphism.Geometry.Linearization.SectionChart
import NonlinearBKNMorphism.Geometry.Sections.FirstOrderHiggs

/-!
# The linearized Higgs field on the entire pullback vertical bundle

A holomorphic submersion atlas is supplied in adapted coordinates. Its
transition rule concerns the original nonlinear vector fields, before any
linearization. We prove the overlap rule for their derivatives and construct
one endomorphism-valued field on the actual vertical spaces of the section.
-/

noncomputable section
open TopologicalSpace Filter
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization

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


variable (D : QuotientDbar P) (θ : AlmostHiggsField P) (ι : Type*)

/-- Chart data for the nonlinear Higgs field. The base frames send intrinsic
vectors to coordinate vectors. On a fiber the map K carries one coordinate
system to the other. Pushforward of θ is imposed before differentiation. -/
structure HiggsCharts (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] where
  dom : ι → Set S
  cover : ∀ s, ∃ i, s ∈ dom i
  coord : ι → S → B
  e : ι → B → S
  g : ι → X → W
  k : ι → B × W → X
  open_dom : ∀ i, IsOpen (dom i)
  chart : ∀ i s, s ∈ dom i → MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (coord i) s
  inverse_chart : ∀ i s, s ∈ dom i → MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (e i) (coord i s)
  inverse : ∀ i s, s ∈ dom i → e i (coord i s) = s
  chart_near : ∀ i s, s ∈ dom i → ∀ᶠ t in 𝓝 (coord i s),
    e i t ∈ dom i ∧ coord i (e i t) = t
  right_inv : ∀ i s, s ∈ dom i → ∀ᶠ y in 𝓝 (coord i s, graphValue P u (e i) (g i) (coord i s)),
    P.f (k i y) = e i y.1 ∧ g i (k i y) = y.2
  left_inv : ∀ i s, s ∈ dom i → ∀ᶠ x in 𝓝 (u.map s), k i (coord i (P.f x),g i x) = x
  adapted : ∀ i s, s ∈ dom i → AdaptedAt P u (e i) (g i) (k i) (coord i s)
  canonical : ∀ i s, s ∈ dom i → ∀ b, dbarCoefficient P D (e i) (g i) (k i) b
    (coord i s,graphValue P u (e i) (g i) (coord i s)) = 0
  baseFrame : ∀ i s, s ∈ dom i → B ≃ₗ[ℂ] B
  baseFrame_eq : ∀ i s (hs : s ∈ dom i) b,
    baseD (e i) (coord i s) (baseFrame i s hs b) = b
  frame : ∀ i s, s ∈ dom i → P.T10 (u.map s) ≃ₗ[ℂ] W
  frame_eq : ∀ i s (hs : s ∈ dom i) a,
    frame i s hs a = readCoord (fiberComponentD B V (g i) (u.map s)) a.val
  field : ι → B × W → B →L[ℂ] W
  expression : ∀ i s, s ∈ dom i → ∀ᶠ y in 𝓝 (coord i s, graphValue P u (e i) (g i) (coord i s)),
    ∀ b, field i y b = readCoord (fiberComponentD B V (g i) (k i y))
      (θ.field (k i y) (baseD (e i) y.1 b)).val
  hol : ∀ i s, s ∈ dom i → ContDiffAt ℂ 2 (field i)
    (coord i s,graphValue P u (e i) (g i) (coord i s))
  integrable : ∀ i s, s ∈ dom i → ∀ b c : B,
    ∀ᶠ z in 𝓝 (graphValue P u (e i) (g i) (coord i s)),
      fieldBracket (fun y => field i (coord i s,y) b) (fun y => field i (coord i s,y) c) z = 0
  overlap : ∀ i j s, s ∈ dom i → s ∈ dom j →
    let zi := graphValue P u (e i) (g i) (coord i s)
    let zj := graphValue P u (e j) (g j) (coord j s)
    ∃ K : W → W, ContDiffAt ℂ 2 K zi ∧ K zi = zj ∧
      (∀ᶠ y in 𝓝 zi, k j (coord j s,K y) = k i (coord i s,y) ∧
        ∀ a : P.T10 (k i (coord i s,y)),
          fderiv ℂ K y (readCoord (fiberComponentD B V (g i) (k i (coord i s,y))) a.val) =
            readCoord (fiberComponentD B V (g j) (k i (coord i s,y))) a.val)

namespace HiggsCharts

variable {P u D θ ι} [IsScalarTower ℝ ℂ W]
    (C : HiggsCharts P u D θ ι W) (h : IsHiggsSection P u D θ)
    {i j : ι} {s : S}

abbrev sectionIn (i : ι) := graphValue P u (C.e i) (C.g i)

include h in
theorem section_holomorphic (hi : s ∈ C.dom i) :
    DifferentiableAt ℂ (C.sectionIn i) (C.coord i s) := by
  let t := C.coord i s
  let y := C.e i t
  have hs := C.adapted i s hi
  have hd : DifferentiableAt ℝ (C.sectionIn i) t := by
    have hc := hs.fiber.comp y ((u.smooth y).mdifferentiableAt (by simp))
    exact mdifferentiableAt_iff_differentiableAt.mp (hc.comp t hs.base)
  apply NonlinearHodge.PaperGeometry.LocalDolbeault.differentiableAt_of_dbar_eq_zero hd
  ext b
  let a := baseD (C.e i) t b
  let z := Classical.choose ((P.T01 (u.map y)).mkQ_surjective
    (dbarLift P D (u.map y) ⟨incl01 a, a, rfl⟩))
  have hz : (P.T01 (u.map y)).mkQ z = dbarLift P D (u.map y) ⟨incl01 a, a, rfl⟩ :=
    Classical.choose_spec ((P.T01 (u.map y)).mkQ_surjective _)
  have hδ : readCoord (baseComponentD P u (C.g i) y) (incl01 a) =
      delta false (C.sectionIn i) t b := by
    rw [delta, sectionIn, graph_fderiv P u hs, graph_fderiv P u hs, hs.complex]
    rfl
  have hc : dbarCoefficient P D (C.e i) (C.g i) (C.k i) b (t,C.sectionIn i t) =
      readCoord (fiberComponentD B V (C.g i) (u.map y)) z := by
    exact congrArg (fun x => readCoord (fiberComponentD B V (C.g i) x)
      (Classical.choose ((P.T01 x).mkQ_surjective (dbarLift P D x ⟨incl01 a,a,rfl⟩)))) hs.decode
  have he := dbar_local P u D (C.g i) y hs.fiber hs.relative a z hz
  rw [hδ, ← hc, C.canonical i s hi b, sub_zero,
    (isHiggsSection_iff P u D θ).mp h |>.1 y] at he
  change delta false (C.sectionIn i) t b = 0
  rw [← he]
  change (2 : ℂ)⁻¹ • (_ + Complex.I • _) = _
  simp

omit [IsScalarTower ℝ ℂ W] in
theorem decode (hi : s ∈ C.dom i) :
    ∀ᶠ t in 𝓝 (C.coord i s), C.k i (t,C.sectionIn i t) = u.map (C.e i t) := by
  have hc := (u.smooth.continuous.continuousAt).comp (C.inverse_chart i s hi).continuousAt
  have he := C.left_inv i s hi
  have he' : ∀ᶠ x in 𝓝 (u.map (C.e i (C.coord i s))),
      C.k i (C.coord i (P.f x),C.g i x) = x := by rwa [C.inverse i s hi]
  filter_upwards [hc.eventually he', C.chart_near i s hi] with t ht ht'
  change C.k i (C.coord i (P.f (u.map (C.e i t))),C.g i (u.map (C.e i t))) = _ at ht
  rw [u.right, ht'.2] at ht
  exact ht

include h in
theorem field_zero (hi : s ∈ C.dom i) :
    ∀ᶠ t in 𝓝 (C.coord i s), C.field i (t,C.sectionIn i t) = 0 := by
  have dc := continuousAt_id.prodMk (C.section_holomorphic h hi).continuousAt
  filter_upwards [dc.eventually (C.expression i s hi), C.decode hi] with t he hd
  ext b
  change C.field i (t,C.sectionIn i t) b = 0
  have heq : C.field i (t,C.sectionIn i t) b =
      readCoord (fiberComponentD B V (C.g i) (C.k i (t,C.sectionIn i t)))
        (θ.field (C.k i (t,C.sectionIn i t)) (baseD (C.e i) t b)).val := he b
  have ez := ((isHiggsSection_iff_pseudo P u D θ).mp h).2 (C.e i t)
  rw [heq, hd, ez, LinearMap.zero_apply]
  simp [readCoord]

/-- The coordinate matrix on the base chart with no auxiliary
Christoffel term. A Higgs section makes that term vanish. -/
def matrix (i : ι) (b : B) (t : B) : W →L[ℂ] W :=
  fderiv ℂ (fun z => C.field i (t,z) b) (C.sectionIn i t)

include h in
theorem matrix_eq (hi : s ∈ C.dom i) (b : B)
    (A : B × W → W →L[ℂ] W →L[ℂ] W) :
    linearHiggs A (fun p => C.field i p b) (C.sectionIn i) (C.coord i s) =
      C.matrix i b (C.coord i s) := by
  apply linearHiggs_at_zero
  rw [(C.field_zero h hi).self_of_nhds]
  rfl

include h in
theorem matrix_laws (hi : s ∈ C.dom i) :
    (∀ b, DifferentiableAt ℂ (C.matrix i b) (C.coord i s)) ∧
    (∀ b c, (C.matrix i b (C.coord i s)).comp (C.matrix i c (C.coord i s)) =
      (C.matrix i c (C.coord i s)).comp (C.matrix i b (C.coord i s))) ∧
    (∀ b c, C.matrix i (b+c) (C.coord i s) =
      C.matrix i b (C.coord i s) + C.matrix i c (C.coord i s)) ∧
    (∀ (a : ℂ) b, C.matrix i (a • b) (C.coord i s) = a • C.matrix i b (C.coord i s)) := by
  refine ⟨?_, ?_⟩
  · intro b
    exact holomorphic_verticalD ((C.hol i s hi).clm_apply (contDiffAt_const (c := b)))
      (C.section_holomorphic h hi)
  · have E := (higgs_section (C.field i) (C.hol i s hi) (C.section_holomorphic h hi)
      (C.field_zero h hi) (C.integrable i s hi) 0 0).2.2
    simpa only [C.matrix_eq h hi] using E

omit [IsScalarTower ℝ ℂ W] in
private theorem smooth_slice (hi : s ∈ C.dom i) (b : B) :
    DifferentiableAt ℂ (fun z => C.field i (C.coord i s,z) b) (C.sectionIn i (C.coord i s)) := by
  have d := (C.hol i s hi).differentiableAt two_ne_zero
  exact (d.hasFDerivAt.comp _ ((hasFDerivAt_const (𝕜 := ℂ) (C.coord i s)
    (C.sectionIn i (C.coord i s))).prodMk (hasFDerivAt_id _))).differentiableAt.clm_apply
      (differentiableAt_const b)

/-- An intrinsic value computed using the chosen frame i. -/
def localEnd (i : ι) (s : S) (hi : s ∈ C.dom i) (b : B) :
    Module.End ℂ (P.T10 (u.map s)) :=
  (C.frame i s hi).symm.toLinearMap.comp
    ((C.matrix i (C.baseFrame i s hi b) (C.coord i s)).toLinearMap.comp
      (C.frame i s hi).toLinearMap)

omit [IsScalarTower ℝ ℂ W] in
theorem localEnd_read (hi : s ∈ C.dom i) (b : B) (a : P.T10 (u.map s)) :
    C.frame i s hi (C.localEnd i s hi b a) =
      C.matrix i (C.baseFrame i s hi b) (C.coord i s) (C.frame i s hi a) :=
  (C.frame i s hi).apply_symm_apply _

include h in
theorem localEnd_agree (hi : s ∈ C.dom i) (hj : s ∈ C.dom j) (b : B) :
    C.localEnd i s hi b = C.localEnd j s hj b := by
  obtain ⟨K,hK,he,hov⟩ := C.overlap i j s hi hj
  let zi := C.sectionIn i (C.coord i s)
  have eqi : C.k i (C.coord i s,zi) = u.map s :=
    (C.adapted i s hi).decode.trans (congrArg u.map (C.inverse i s hi))
  have hframe (a : P.T10 (u.map s)) :
      fderiv ℂ K zi (C.frame i s hi a) = C.frame j s hj a := by
    rw [C.frame_eq, C.frame_eq]
    have ea : ∀ a : P.T10 (C.k i (C.coord i s,zi)),
        fderiv ℂ K zi (readCoord (fiberComponentD B V (C.g i) (C.k i (C.coord i s,zi))) a.val) =
          readCoord (fiberComponentD B V (C.g j) (C.k i (C.coord i s,zi))) a.val :=
      hov.self_of_nhds.2
    rw [eqi] at ea
    exact ea a
  have hpush (v : B) : ∀ᶠ y in 𝓝 zi, C.field j (C.coord j s,K y) (C.baseFrame j s hj v) =
        fderiv ℂ K y (C.field i (C.coord i s,y) (C.baseFrame i s hi v)) := by
    have dc : ContinuousAt (fun y => (C.coord j s, K y)) zi :=
      continuousAt_const.prodMk hK.continuousAt
    have di : ContinuousAt (fun y => (C.coord i s,y)) zi :=
      continuousAt_const.prodMk continuousAt_id
    have ej := C.expression j s hj
    rw [← he] at ej
    filter_upwards [hov, di.eventually (C.expression i s hi), dc.eventually ej] with y hy ei ej
    have hi' := ei (C.baseFrame i s hi v)
    have hj' := ej (C.baseFrame j s hj v)
    rw [C.baseFrame_eq] at hi'
    rw [C.baseFrame_eq, hy.1] at hj'
    rw [hi', hj', hy.2]
  let F := fun z => C.field i (C.coord i s,z) (C.baseFrame i s hi b)
  let G := fun z => C.field j (C.coord j s,z) (C.baseFrame j s hj b)
  have hz : F (C.sectionIn i (C.coord i s)) = 0 := by
    unfold F
    rw [(C.field_zero h hi).self_of_nhds]
    rfl
  have hg : DifferentiableAt ℂ G (K (C.sectionIn i (C.coord i s))) := by
    rw [he]
    exact C.smooth_slice hj _
  have d := verticalD_naturality hK (C.smooth_slice hi _) hg hz (hpush b)
  rw [he] at d
  ext a : 1
  apply (C.frame j s hj).injective
  rw [← hframe (C.localEnd i s hi b a), C.localEnd_read, C.localEnd_read, ← hframe a]
  exact (DFunLike.congr_fun d (C.frame i s hi a)).symm

/-- Use any chart containing s to obtain a genuine endomorphism-valued one-form
on the vertical spaces of the actual section. -/
def globalField (h : IsHiggsSection P u D θ) (s : S) :
    B →ₗ[ℂ] Module.End ℂ (P.T10 (u.map s)) := by
  let i := Classical.choose (C.cover s)
  have hi : s ∈ C.dom i := Classical.choose_spec (C.cover s)
  exact {
    toFun := C.localEnd i s hi
    map_add' := by
      intro b c
      ext a : 1
      apply (C.frame i s hi).injective
      rw [C.localEnd_read, map_add, (C.matrix_laws h hi).2.2.1,
        add_apply, LinearMap.add_apply, map_add, C.localEnd_read, C.localEnd_read]
    map_smul' := by
      intro a b
      ext r : 1
      apply (C.frame i s hi).injective
      rw [C.localEnd_read, map_smul, (C.matrix_laws h hi).2.2.2,
        smul_apply, LinearMap.smul_apply, map_smul, C.localEnd_read]
      rfl }

theorem globalField_read (h : IsHiggsSection P u D θ) (hi : s ∈ C.dom i)
    (b : B) (a : P.T10 (u.map s)) :
    C.frame i s hi (C.globalField h s b a) =
      C.matrix i (C.baseFrame i s hi b) (C.coord i s) (C.frame i s hi a) := by
  let j := Classical.choose (C.cover s)
  have hj : s ∈ C.dom j := Classical.choose_spec (C.cover s)
  change C.frame i s hi (C.localEnd j s hj b a) = _
  rw [C.localEnd_agree h hj hi, C.localEnd_read]

theorem globalField_commute (h : IsHiggsSection P u D θ) (s : S) (b c : B) :
    (C.globalField h s b).comp (C.globalField h s c) =
      (C.globalField h s c).comp (C.globalField h s b) := by
  obtain ⟨i,hi⟩ := C.cover s
  ext a : 1
  apply (C.frame i s hi).injective
  simp only [LinearMap.comp_apply, C.globalField_read h hi]
  exact DFunLike.congr_fun ((C.matrix_laws h hi).2.1 _ _) (C.frame i s hi a)

/-- A global field agrees with the fiber derivative for every choice of
auxiliary connection in every chart. -/
def Represents (T : ∀ s : S, B →ₗ[ℂ] Module.End ℂ (P.T10 (u.map s))) : Prop :=
  ∀ i s (hs : s ∈ C.dom i) b (a : P.T10 (u.map s))
    (A : B × W → W →L[ℂ] W →L[ℂ] W),
    C.frame i s hs (T s b a) =
      linearHiggs A (fun p => C.field i p (C.baseFrame i s hs b)) (C.sectionIn i)
        (C.coord i s) (C.frame i s hs a)

/-- Proposition `prop:higgs_section_linearized_higgs`, global form.
The unique field represents every auxiliary connection, is holomorphic in
all of the supplied frames, and satisfies the Higgs commutation equation
on the actual fibers of u* T₍X/S₎. -/
theorem linearized_higgs_bundle (h : IsHiggsSection P u D θ) :
    ∃! T : ∀ s : S, B →ₗ[ℂ] Module.End ℂ (P.T10 (u.map s)),
      C.Represents T ∧
      (∀ i s (_hs : s ∈ C.dom i) (b : B), DifferentiableAt ℂ (C.matrix i b) (C.coord i s)) ∧
      (∀ s b c, (T s b).comp (T s c) = (T s c).comp (T s b)) := by
  refine ⟨C.globalField h, ⟨?_, fun _ _ hs => (C.matrix_laws h hs).1,
    C.globalField_commute h⟩, ?_⟩
  · intro i s hi b a A
    rw [C.matrix_eq h hi, C.globalField_read h hi]
  · rintro T ⟨hT, _, _⟩
    funext s
    obtain ⟨i,hi⟩ := C.cover s
    ext b a : 2
    apply (C.frame i s hi).injective
    rw [hT i s hi b a 0, C.matrix_eq h hi, C.globalField_read h hi]

end HiggsCharts
end NonlinearBKNMorphism.Linearization
