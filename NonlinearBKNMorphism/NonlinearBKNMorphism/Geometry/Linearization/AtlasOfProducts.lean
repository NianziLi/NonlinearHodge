import NonlinearBKNMorphism.Geometry.Linearization.AdaptedProduct

/-!
# The second derivative from a cover by adapted product charts

This is the geometric input to Proposition 2.22. The chart data are
independent of the connection. The hypotheses on the splittings test
holomorphicity along the fibers only. Smoothness over the base, the
frames and their transformations are constructed here.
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

namespace ProductChart

variable {P} (C : ProductChart P W) {s : S}

/-- The part of the base covered by a given chart along the section. -/
def domain := u.map ⁻¹' C.c.source

abbrev localGraph : B → W := graphValue P u C.d.symm C.g

abbrev point (s : S) := (C.d s, C.localGraph u (C.d s))

theorem isOpen_domain : IsOpen (C.domain u) :=
  C.c.open_source.preimage u.smooth.continuous

variable {u} (hs : s ∈ C.domain u)

include hs in
theorem in_base : s ∈ C.d.source := by
  rw [← u.right s]
  exact (C.over (u.map s) hs).1

include hs in
theorem point_eq : C.point u s = C.c (u.map s) := by
  apply Prod.ext
  · change C.d s = _
    rw [(C.over _ hs).2,u.right]
  · change C.g (u.map (C.d.symm (C.d s))) = _
    rw [C.d.left_inv (C.in_base hs)]

include hs in
theorem in_target : C.point u s ∈ C.c.target := by
  rw [C.point_eq hs]
  exact C.c.map_source hs

include hs in
theorem point_inv : C.c.symm (C.point u s) = u.map s := by
  rw [C.point_eq hs,C.c.left_inv hs]

include hs in
theorem graph_near :
    ∀ᶠ t in 𝓝 (C.d s), C.d.symm t ∈ C.domain u ∧ C.d (C.d.symm t) = t := by
  have ht := C.d.map_source (C.in_base hs)
  have hn : ∀ᶠ x in 𝓝 (C.d.symm (C.d s)), x ∈ C.domain u := by
    rw [C.d.left_inv (C.in_base hs)]
    exact (C.isOpen_domain u).mem_nhds hs
  filter_upwards [(C.invBaseAt ht).continuousAt.eventually hn, C.d.open_target.mem_nhds ht]
    with t h h'
  exact ⟨h,C.d.right_inv h'⟩

include hs in
theorem adapted : AdaptedAt P u C.d.symm C.g C.c.symm (C.d s) := by
  have ht := C.d.map_source (C.in_base hs)
  refine ⟨(C.invBaseAt ht).mdifferentiableAt (by simp), C.inv_complex ht, ?_, ?_, ?_⟩
  · rw [C.d.left_inv (C.in_base hs)]
    exact (C.fiberAt hs).mdifferentiableAt (by simp)
  · rw [C.d.left_inv (C.in_base hs)]
    exact C.cr _ hs
  · exact (C.point_inv hs).trans (congrArg u.map (C.d.left_inv (C.in_base hs)).symm)

include hs in
theorem graph_smooth : ContDiffAt ℝ ∞ (C.localGraph u) (C.d s) := by
  have dg := (C.fiberAt hs).comp s (u.smooth s)
  have de := C.invBaseAt (C.d.map_source (C.in_base hs))
  exact contMDiffAt_iff_contDiffAt.mp (dg.comp_of_eq de (C.d.left_inv (C.in_base hs)))

/-- The original coefficient, evaluated at an arbitrary fixed direction. -/
abbrev field (p : Bool) (b : B) :=
  coefficient P A D p C.d.symm C.g C.c.symm b

variable [IsScalarTower ℝ ℂ W] [IsManifold 𝓘(ℝ,B) ∞ S]

include hs in
theorem field_smooth (p : Bool) (b : B) :
    ContDiffAt ℝ ∞ (C.field A D p b) (C.point u s) := by
  let a := fun y => baseD C.d.symm (C.d (P.f y)) b
  have h₁ : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f (u.map s)) (P.f y) (a y))
      (u.map s) := by
    apply smooth_base_input (e := C.d.symm) (d := C.d) _ _ _ _ b
    · rw [u.right]
      exact C.baseAt (C.in_base hs)
    · rw [u.right]
      exact C.invBaseAt (C.d.map_source (C.in_base hs))
    · rw [u.right]
      filter_upwards [C.d.open_source.mem_nhds (C.in_base hs)] with y hy
      exact C.d.left_inv hy
    · rw [u.right]
      filter_upwards [C.d.open_source.mem_nhds (C.in_base hs)] with y hy
      exact (C.invBaseAt (C.d.map_source hy)).mdifferentiableAt (by simp)
  have hcr : ∀ᶠ x in 𝓝 (u.map s), VerticalCR P C.g x := by
    filter_upwards [C.c.open_source.mem_nhds hs] with x hx
    exact C.cr x hx
  have h₂ := smooth_read A D (a := a) h₁ (C.fiberAt hs) hcr p
  have h₃ := h₂.comp_of_eq (C.invAt (C.in_target hs)) (C.point_inv hs)
  apply (contMDiffAt_iff_contDiffAt.mp h₃).congr_of_eventuallyEq
  filter_upwards [C.c.open_target.mem_nhds (C.in_target hs)] with y hy
  have hv := (C.over _ (C.c.map_target hy)).2
  rw [C.c.right_inv hy] at hv
  unfold field coefficient
  rw [Function.comp_apply]
  unfold a
  rw [← hv]

variable (C' : ProductChart P W) (hs' : s ∈ C'.domain u)

include hs hs' in
omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem change {L L' : B × W → W →L[ℂ] W →L[ℂ] W}
    (h : Christoffel (C.transition C') L L' (C.d s) (C'.d s) (C.localGraph u (C.d s))) :
    Change P u C.d C.d.symm C'.d.symm C.g C'.g C.c.symm C'.c.symm
      (C.baseTransition C') (C.transition C') L L' (C.d s) := by
  have ht := C.d.map_source (C.in_base hs)
  have hk := C.invAt (C.in_target hs)
  have h₀ : C.c.symm (C.point u s) ∈ C'.c.source := by rwa [C.point_inv hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contMDiffAt_iff_contDiffAt.mp
      ((C'.base_hol (C'.in_base hs')).comp_of_eq (C.inv_hol ht) (C.d.left_inv (C.in_base hs)))
  · have e : C.d.symm (C.d s) ∈ C'.d.source := by
      rw [C.d.left_inv (C.in_base hs)]
      exact C'.in_base hs'
    filter_upwards [(C.invBaseAt ht).continuousAt.eventually (C'.d.open_source.mem_nhds e)]
      with y hy
    exact C'.d.left_inv hy
  · exact (contMDiffAt_iff_contDiffAt.mp ((C'.fiberAt h₀).comp _ hk)).of_le (by simp)
  · filter_upwards [C.c.open_target.mem_nhds (C.in_target hs),
      hk.continuousAt.eventually (C'.c.open_source.mem_nhds h₀)] with y hy hy'
    exact C.fiber_change C' hy hy'
  · unfold baseTransition
    rwa [C.d.left_inv (C.in_base hs)]

end ProductChart

/-- A family of product charts containing the image of the section. -/
structure ProductCover (ι : Type*) (W : Type u)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] where
  chart : ι → ProductChart P W
  cover : ∀ s, ∃ i, s ∈ (chart i).domain u

namespace ProductCover

variable {P u} {ι : Type*} (F : ProductCover P u ι W)

/-- Relative holomorphicity of the (1,0) lift and the lifting condition
for the (0,1) operator, tested on fiber slices through the section. -/
def Relative : Prop :=
  ∀ i s, s ∈ (F.chart i).domain u → ∀ p b,
    DifferentiableAt ℂ (fun z => (F.chart i).field A D p b ((F.chart i).d s,z))
      ((F.chart i).localGraph u ((F.chart i).d s))

/-- Coordinate description of a torsion-free fiber connection.
Only the values along u and the transition rule at those points are used. -/
structure Symbols where
  value : ι → B × W → W →L[ℂ] W →L[ℂ] W
  symmetric : ∀ i s, s ∈ (F.chart i).domain u → ∀ a b,
    value i ((F.chart i).point u s) a b = value i ((F.chart i).point u s) b a
  compatible : ∀ i j s, s ∈ (F.chart i).domain u → s ∈ (F.chart j).domain u →
    Christoffel ((F.chart i).transition (F.chart j)) (value i) (value j)
      ((F.chart i).d s) ((F.chart j).d s) ((F.chart i).localGraph u ((F.chart i).d s))

variable [IsScalarTower ℝ ℂ W] [IsManifold 𝓘(ℝ,B) ∞ S]
    {A D} (h : F.Relative A D) (L : F.Symbols)

/-- Construct the complete descent data, including the two frames and
coefficient regularity, from the product charts and the fiber connection. -/
def charts (h : F.Relative A D) (L : F.Symbols) : Charts P u A D ι W where
  dom i := (F.chart i).domain u
  cover := F.cover
  coord i := (F.chart i).d
  e i := (F.chart i).d.symm
  g i := (F.chart i).g
  k i := (F.chart i).c.symm
  C := L.value
  inverse i _ hi := (F.chart i).d.left_inv ((F.chart i).in_base hi)
  near i _ hi := (F.chart i).graph_near hi
  adapted i _ hi := (F.chart i).adapted hi
  graph i _ hi := ((F.chart i).graph_smooth hi).of_le (by simp)
  rel i s hi p b :=
    ⟨((F.chart i).field_smooth A D hi p b).differentiableAt (by simp), h i s hi p b⟩
  torsion := L.symmetric
  frame i s hi := (F.chart i).frame (x := u.map s) hi
  frame_eq i s hi := (F.chart i).frame_read (x := u.map s) hi
  baseFrame i _ hi := (F.chart i).baseFrame ((F.chart i).in_base hi)
  base_eq i _ hi := (F.chart i).base_left ((F.chart i).in_base hi)
  overlap i j s hi hj := by
    refine ⟨(F.chart i).baseTransition (F.chart j), (F.chart i).transition (F.chart j),
      ?_, (F.chart i).change hi (F.chart j) hj (L.compatible i j s hi hj)⟩
    exact congrArg (F.chart j).d ((F.chart i).d.left_inv ((F.chart i).in_base hi))

theorem atlas_smooth : (F.charts h L).SmoothAtlas where
  isOpen i := (F.chart i).isOpen_domain u
  coord i _ hi := (F.chart i).baseAt ((F.chart i).in_base hi)
  base i _ hi := (F.chart i).invBaseAt ((F.chart i).d.map_source ((F.chart i).in_base hi))
  fiber i s hi := (F.chart i).fiberAt (x := u.map s) hi
  inverse i _ hi := (F.chart i).invAt ((F.chart i).in_target hi)
  cr i s hi := by
    filter_upwards [(F.chart i).c.open_source.mem_nhds (show u.map s ∈ (F.chart i).c.source from hi)]
      with x hx
    exact (F.chart i).cr x hx

/-- Proposition 2.22 from ordinary adapted coordinates. The only inputs on
the horizontal operators beyond the original quotient definitions are the
two fiber holomorphicity conditions. -/
theorem second_of_products (p q : Bool) :
    let C := F.charts h L
    ∃! T : Charts.TypedTensor P u p q × Charts.TypedTensor P u p q,
      C.SmoothTensor T.1 ∧ C.SmoothTensor T.2 ∧
      C.RepresentsSecond p q (fun s b c => T.1 s b c) ∧
      C.RepresentsCurvature p q (fun s b c => T.2 s b c) ∧ T.1 = -T.2 :=
  (F.charts h L).smooth_second_of_atlas (F.atlas_smooth h L) p q

end ProductCover

end NonlinearBKNMorphism.Linearization.Curved
