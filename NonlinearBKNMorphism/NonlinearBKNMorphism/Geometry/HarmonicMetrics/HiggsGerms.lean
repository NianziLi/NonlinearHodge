import NonlinearBKNMorphism.Geometry.HarmonicMetric.SmoothHiggsMap

/-! Local coordinate description of maps of nonlinear Higgs bundles.
A morphism is a map over the base whose germ has a real differential
complex-linear for the two specified complex structures and carrying
one Higgs tensor to the other. Charts here are smooth product charts,
which need not be holomorphic for the deformed Dolbeault operator. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- The data needed to test a morphism at each point. Integrability
belongs to the class of objects, not to the morphism test. -/
structure Coordinates (S : ComplexManifold.{0}) where
  total : Type
  π : total → S.carrier
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  center : total → E
  chart : total → E → total
  centered : ∀ x, chart x (center x) = x
  J : total → E → E
  θ : total → S.model → E

instance {S : ComplexManifold.{0}} (C : Coordinates S) : NormedAddCommGroup C.E := C.norm
instance {S : ComplexManifold.{0}} (C : Coordinates S) : NormedSpace ℝ C.E := C.space

variable {S : ComplexManifold.{0}} (X Y : Coordinates S)

/-- Pointwise local test for a real differential carrying the complex
structure and the vertical Higgs vector fields. -/
def ChartTest (F : X.total → Y.total) (x : X.total) : Prop :=
  ∃ (f : X.E → Y.E) (D : X.E →L[ℝ] Y.E),
    f (X.center x) = Y.center (F x) ∧
    HasFDerivAt f D (X.center x) ∧
    (∀ᶠ z in 𝓝 (X.center x), F (X.chart x z) = Y.chart (F x) (f z)) ∧
    (∀ v, D (X.J x v) = Y.J (F x) (D v)) ∧
    ∀ v, D (X.θ x v) = Y.θ (F x) v

structure Hom where
  map : X.total → Y.total
  over : ∀ x, Y.π (map x) = X.π x
  holomorphic : ∀ x, ChartTest X Y map x

variable {X Y} {Z : Coordinates S}

@[ext] theorem Hom.ext {F G : Hom X Y} (h : ∀ x, F.map x = G.map x) : F = G := by
  cases F
  cases G
  congr
  exact funext h

def identity (X : Coordinates S) : Hom X X where
  map := id
  over _ := rfl
  holomorphic _ :=
    ⟨id,ContinuousLinearMap.id ℝ X.E,rfl,hasFDerivAt_id _,Eventually.of_forall fun _ => rfl,
      fun _ => rfl,fun _ => rfl⟩

def compose (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  map := G.map ∘ F.map
  over x := (G.over _).trans (F.over x)
  holomorphic x := by
    obtain ⟨f,D,hf,hd,ef,hj,ht⟩ := F.holomorphic x
    obtain ⟨g,T,hg,he,eg,hk,hu⟩ := G.holomorphic (F.map x)
    refine ⟨g ∘ f,T.comp D,?_,?_,?_,?_,?_⟩
    · rw [Function.comp_apply,hf,hg]
      rfl
    · exact HasFDerivAt.comp _ (hf.symm ▸ he : HasFDerivAt g T (f (X.center x))) hd
    · have hc : Tendsto f (𝓝 (X.center x)) (𝓝 (Y.center (F.map x))) := by
        rw [← hf]
        exact hd.continuousAt
      filter_upwards [ef,hc.eventually eg] with z hz hz'
      exact (congrArg G.map hz).trans hz'
    · intro v
      rw [ContinuousLinearMap.comp_apply,hj,hk]
      rfl
    · intro v
      rw [ContinuousLinearMap.comp_apply,ht,hu]
      rfl

/-- Use the same morphism test on any specified class of presentations.
The witnesses for chart germs are properties, never data of the arrow. -/
abbrev category {O : Type 1} (C : O → Coordinates S) : Category.{0} O where
  Hom X Y := Hom (C X) (C Y)
  id X := identity (C X)
  comp F G := compose F G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

/-- In an ordinary holomorphic atlas this test uses the classical
complex structure on the chart model. -/
def classicalCharts (H : HiggsMorphisms.Object S) : Coordinates S where
  total := H.total.carrier
  π := H.projection
  E := H.total.model
  center x := chartAt H.total.model x x
  chart x := (chartAt H.total.model x).symm
  centered x := (chartAt H.total.model x).left_inv (mem_chart_source _ _)
  J _ v := Complex.I • v
  θ x v := H.theta x v

variable (A B : HiggsMorphisms.Object S)

theorem classical_test (F : A.total.carrier → B.total.carrier) (x : A.total.carrier) :
    ChartTest (classicalCharts A) (classicalCharts B) F x ↔
    MDifferentiableAt J(A.total) J(B.total) F x ∧
      ∀ v : S.model, mfderiv J(A.total) J(B.total) F x (A.theta x v) = B.theta (F x) v := by
  let a := chartAt A.total.model x
  let b := chartAt B.total.model (F x)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : F x ∈ b.source := mem_chart_source _ _
  let g := writtenInExtChartAt J(A.total) J(B.total) x F
  constructor
  · rintro ⟨f,D,hf,hd,ef,hj,ht⟩
    change f (a x) = b (F x) at hf
    change ∀ᶠ z in 𝓝 (a x), F (a.symm z) = b.symm (f z) at ef
    have hf' : f (a x) ∈ b.target := by rw [hf]; exact b.map_source hb
    have hfg : g =ᶠ[𝓝 (a x)] f := by
      filter_upwards [ef,hd.continuousAt.eventually (b.open_target.eventually_mem hf')] with z hz hz'
      change b (F (a.symm z)) = _
      rw [hz,b.right_inv hz']
    have hc : ContinuousAt F x := by
      have hc' : ContinuousAt (F ∘ a.symm) (a x) :=
        ((b.symm.continuousAt hf').comp hd.continuousAt).congr (show F ∘ a.symm =ᶠ[𝓝 (a x)] b.symm ∘ f from ef).symm
      apply (hc'.comp (a.continuousAt ha)).congr
      filter_upwards [a.open_source.eventually_mem ha] with y hy
      exact congrArg F (a.left_inv hy)
    let d : A.total.model →L[ℝ] B.total.model := D
    have hi (v : A.total.model) : d (Complex.I • v) = Complex.I • d v := hj v
    have hr : HasFDerivAt g d (a x) := hd.congr_of_eventuallyEq hfg
    have hm : MDifferentiableAt J(A.total) J(B.total) F x := by
      apply mdifferentiableAt_of_complex_realChartDerivative hc hr.differentiableAt
      intro v
      change fderiv ℝ g (a x) _ = Complex.I • fderiv ℝ g (a x) _
      rw [hr.fderiv]
      exact hi v
    let T : A.total.model →L[ℂ] B.total.model := mfderiv J(A.total) J(B.total) F x
    have hc' : HasFDerivAt g T (a x) := hm.hasMFDerivAt.2.hasFDerivAt (by simp)
    have he := (hc'.restrictScalars ℝ).unique hr
    refine ⟨hm,fun v => ?_⟩
    exact (congrArg (fun z : A.total.model →L[ℝ] B.total.model => z (A.theta x v)) he).trans (ht v)
  · rintro ⟨hF,ht⟩
    let T : A.total.model →L[ℂ] B.total.model := mfderiv J(A.total) J(B.total) F x
    have hd : HasFDerivAt g T (a x) := hF.hasMFDerivAt.2.hasFDerivAt (by simp)
    refine ⟨g,T.restrictScalars ℝ,?_,hd.restrictScalars ℝ,?_,?_,ht⟩
    · change b (F (a.symm (a x))) = b (F x)
      rw [a.left_inv ha]
    · have hm : F (a.symm (a x)) ∈ b.source := by rw [a.left_inv ha]; exact hb
      have hc := (show ContinuousAt F (a.symm (a x)) by rw [a.left_inv ha]; exact hF.continuousAt)
      exact ((hc.comp (a.symm.continuousAt (a.map_source ha))).eventually
        (b.open_source.eventually_mem hm)).mono fun _ h => (b.left_inv h).symm
    · exact fun v : A.total.model => map_smul T Complex.I v

end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
